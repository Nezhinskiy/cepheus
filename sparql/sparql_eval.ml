(* The algebra evaluated (SPARQL 1.1 Query Language, section 18.5) over a Cepheus view: a basic graph pattern is
   Cepheus questions (Sparql_data.bgp), the operators above it work on solution sequences, lists of arrays of terms
   (bag semantics: duplicates until DISTINCT). A join whose right side is a basic graph pattern or a path, and whose
   left side is small, asks the right side once for each left solution with its values in place (a bind join), so
   that "the products of this producer" is an index lookup, not a scan joined later. EXISTS substitutes the row's
   values in its pattern (18.6). Limits: a deadline (looked at in every loop), a bound on the rows any step holds,
   and one on the bytes the query takes (Sparql_budget), each looked at as the rows are made.

   The bytes: what an [eval] leaves held is its answer's, its rows and their terms; the answers it was made from are
   given back as it ends (their terms stay counted while the new rows may name them). A loop that makes texts it
   keeps nothing of puts [held] back to where it was after each row. *)

open Sparql_ast
module S = Sparql_term
module D = Sparql_data
module F = Sparql_func
module B = Sparql_budget

type sol = S.t option array

exception Limit of string

type dataset = { default : D.gkey list; named : string list option (* None: every named graph of the store *) }

type limits = { max_rows : int; bind_join : int; max_path_nodes : int }

(* the bounds of a query: the solutions a step may hold (each step's answer is held whole: this bounds a query's
   memory, some hundred bytes a solution; the option [memory] bounds it in bytes), the left side's size under which a join asks the right side row by row, the
   nodes a path's closure may reach from one start *)
let default_limits = { max_rows = 1_000_000; bind_join = 256; max_path_nodes = 1_000_000 }

(* SERVICE: what asks a remote endpoint (Cepheus_sparql's, off unless its IRI is allowed): the pattern's text and
   the variables, the rows back *)
type service = string -> string -> string list -> (string list * S.t option list list, string) result

type env = {
  d : D.t;
  gs : D.gkey list;  (* the active graphs *)
  vars : (string, int) Hashtbl.t;
  nv : int;
  fctx : F.ctx;
  ds : dataset;
  fixed : sol option;  (* EXISTS's row: its variables are constants *)
  limits : limits;
  service : service option;
}

let var_index env v = match Hashtbl.find_opt env.vars v with Some i -> i | None -> -1

let check env n = D.check_time env.d; if n > env.limits.max_rows then raise (Limit (Printf.sprintf "more than %d solutions in one step" env.limits.max_rows))

(* the solutions a step makes, newest first: each counted, and its bytes held, as it is made *)
type out = { mutable rows : sol list; mutable n : int }

let out () = { rows = []; n = 0 }

let push env o s =
  let b = env.d.b in
  B.hold b (B.row_bytes env.nv);
  B.work b 1;
  o.rows <- s :: o.rows;
  o.n <- o.n + 1;
  if o.n > env.limits.max_rows then check env o.n

(* [n] solutions of a step before are dropped, their terms not (the new ones may name them) *)
let drop env n = env.d.b.held <- env.d.b.held - (n * B.row_bytes env.nv)

(* a step's answer when it kept few of what it read: held for itself alone *)
let settle env before (l : sol list) =
  let b = env.d.b in
  if B.bounded b then b.held <- min b.held (List.fold_left (fun n s -> B.work b 1; n + B.sol_bytes s) before l)

(* [f s], its texts of the moment given back but for its value's own; None: an error, no value *)
let value (b : B.t) f s =
  let m = b.held in
  match f s with
  | t -> b.held <- m + min (b.held - m) (B.term_bytes t); Some t
  | exception S.Error _ -> b.held <- m; None

(* a list filtered, its texts of the moment given back after each row *)
let sift env f l =
  let b = env.d.b in
  let m = b.held in
  List.filter (fun x -> B.work b 1; let r = f x in b.held <- m; r) l

(* a list sorted, its two other copies held meanwhile *)
let sorted (b : B.t) cmp l =
  let m = b.held in
  B.hold b (48 * List.length l);
  let l = List.stable_sort (fun x y -> B.work b 4; cmp x y) l in
  b.held <- m;
  l

(* ---- solutions ---- *)

let compatible (a : sol) (b : sol) =
  let ok = ref true and i = ref 0 and n = Array.length a in
  while !ok && !i < n do
    (match a.(!i), b.(!i) with Some x, Some y -> if x <> y then ok := false | _ -> ());
    incr i
  done;
  !ok

let merge (a : sol) (b : sol) = Array.mapi (fun i x -> match x with Some _ -> x | None -> b.(i)) a

(* the variables bound in every solution of both lists *)
let shared_keys env (l : sol list) (r : sol list) =
  let all = Array.make env.nv true in
  let look = List.iter (fun s -> B.work env.d.b 1; Array.iteri (fun i x -> if x = None then all.(i) <- false) s) in
  if l = [] || r = [] then [] else (look l; look r; List.filter (fun i -> all.(i)) (List.init env.nv Fun.id))

(* the solutions of the right side by their values of the keys, each list in its order *)
let hashed env keys (r : sol list) =
  let b = env.d.b in
  let h = Hashtbl.create (List.length r) and size = B.entry_bytes + 48 + (24 * List.length keys) in
  List.iter
    (fun t ->
      B.hold b size;
      B.work b 1;
      let k = List.map (fun i -> t.(i)) keys in
      match Hashtbl.find_opt h k with Some l -> l := t :: !l | None -> Hashtbl.replace h k (ref [ t ]))
    r;
  Hashtbl.filter_map_inplace (fun _ l -> l := List.rev !l; Some l) h;
  fun (a : sol) -> match Hashtbl.find_opt h (List.map (fun i -> a.(i)) keys) with Some l -> !l | None -> []

(* a hash join of two lists: the pairs that are compatible, in left order *)
let join_lists env (l : sol list) (r : sol list) (f : sol -> sol -> unit) =
  let b = env.d.b in
  let keys = shared_keys env l r in
  let right = if keys = [] || List.length l * List.length r < 4096 then fun _ -> r else hashed env keys r in
  List.iter (fun x -> List.iter (fun y -> B.work b 1; if compatible x y then f x y) (right x)) l

(* ---- expressions ---- *)

let err = S.error

let dedup (b : B.t) l =
  let h = Hashtbl.create (List.length l) in
  let m = b.held in
  let l = List.filter (fun k -> B.work b 1; if Hashtbl.mem h k then false else (B.hold b B.entry_bytes; Hashtbl.replace h k (); true)) l in
  b.held <- m;
  l

(* an expression compiled; each operator evaluated is work, so that one as long as a query's text still stops *)
let rec compile env (e : expr) : sol -> S.t =
  let f = compiled env e in
  match e with
  | Evar _ | Econst _ | Ecall ("BOUND", _) -> f
  | _ -> let b = env.d.b in fun s -> B.work b 1; f s

and compiled env (e : expr) : sol -> S.t =
  let b = env.d.b in
  (* a value read by an operator *)
  let read f s = let t = f s in B.long b t; t in
  match e with
  | Evar v -> (
    let i = var_index env v in
    let fixed = match env.fixed with Some f when i >= 0 -> f.(i) | _ -> None in
    match fixed with
    | Some t -> fun _ -> t
    | None -> if i < 0 then fun _ -> err "?%s is unbound" v else fun s -> (match s.(i) with Some t -> t | None -> err "?%s is unbound" v))
  | Econst t -> let t = D.resolve env.d t in fun _ -> t
  | Eor (x, y) ->
    let a = read (compile env x) and b = read (compile env y) in
    fun s -> (
      match S.ebv (a s) with
      | true -> S.true_
      | false -> S.bool (S.ebv (b s))
      | exception S.Error m -> if (try S.ebv (b s) with S.Error _ -> false) then S.true_ else raise (S.Error m))
  | Eand (x, y) ->
    let a = read (compile env x) and b = read (compile env y) in
    fun s -> (
      match S.ebv (a s) with
      | false -> S.false_
      | true -> S.bool (S.ebv (b s))
      | exception S.Error m -> if (try not (S.ebv (b s)) with S.Error _ -> false) then S.false_ else raise (S.Error m))
  | Ecmp (op, x, y) -> (
    let a = read (compile env x) and b = read (compile env y) in
    match op with
    | `Eq -> fun s -> S.bool (S.equal (a s) (b s))
    | `Ne -> fun s -> S.bool (not (S.equal (a s) (b s)))
    | `Lt -> fun s -> S.bool (S.compare_values (a s) (b s) < 0)
    | `Gt -> fun s -> S.bool (S.compare_values (a s) (b s) > 0)
    | `Le -> fun s -> S.bool (S.compare_values (a s) (b s) <= 0)
    | `Ge -> fun s -> S.bool (S.compare_values (a s) (b s) >= 0))
  | Ein (a, l, neg) ->
    let a = read (compile env a) and l = List.map (fun e -> read (compile env e)) l in
    fun s ->
      let x = a s in
      let found = ref false and error = ref None in
      List.iter (fun e -> B.work b 1; if not !found then match S.equal x (e s) with true -> found := true | false -> () | exception S.Error m -> error := Some m) l;
      if !found then S.bool (not neg) else (match !error with Some m -> raise (S.Error m) | None -> S.bool neg)
  | Earith (op, x, y) ->
    let left = read (compile env x) and right = read (compile env y) in
    fun s ->
      let x = left s and y = right s in
      B.hold b 96;
      (match S.num x, S.num y with Some p, Some q -> S.of_num (S.arith op p q) | _ -> err "arithmetic on other than numbers")
  | Eneg a ->
    let a = read (compile env a) in
    fun s -> (
      B.hold b 96;
      match S.num (a s) with
      | Some (S.I n) -> S.of_num (S.I (S.sub_exact 0 n))
      | Some (S.D d) -> S.of_num (S.D { d with m = -d.m })
      | Some (S.F f) -> S.of_num (S.F (-.f))
      | Some (S.Db f) -> S.of_num (S.Db (-.f))
      | None -> err "minus of other than a number")
  | Eplus a -> let a = read (compile env a) in fun s -> (B.hold b 96; match S.num (a s) with Some n -> S.of_num n | None -> err "plus of other than a number")
  | Enot a -> let a = read (compile env a) in fun s -> S.bool (not (S.ebv (a s)))
  | Ecall ("BOUND", [ Evar v ]) -> (
    let i = var_index env v in
    let fixed = match env.fixed with Some f when i >= 0 -> f.(i) <> None | _ -> false in
    if fixed then fun _ -> S.true_ else if i < 0 then fun _ -> S.false_ else fun s -> S.bool (s.(i) <> None))
  | Ecall ("IF", [ c; x; y ]) ->
    let c = read (compile env c) and yes = compile env x and no = compile env y in
    fun s -> if S.ebv (c s) then yes s else no s
  | Ecall ("COALESCE", l) ->
    let l = List.map (compile env) l in
    fun s ->
      let rec go = function [] -> err "COALESCE: no value" | e :: r -> B.work b 1; (match e s with t -> t | exception S.Error _ -> go r) in
      go l
  | Ecall (name, args) ->
    let args = List.map (compile env) args in
    fun s -> F.call env.fctx name (List.map (fun a -> a s) args)
  | Efunc (iri, args) ->
    let args = List.map (compile env) args in
    fun s -> F.call_iri env.fctx iri (List.map (fun a -> a s) args)
  | Xexists (b, a) ->
    fun s ->
      let fixed = match env.fixed with Some f -> merge s f | None -> s in
      let m = env.d.b.held in
      let rows = eval { env with fixed = Some fixed } env.gs a in
      env.d.b.held <- m;
      S.bool (if b then rows <> [] else rows = [])
  | Eexists _ -> err "EXISTS not translated"
  | Eagg _ -> err "an aggregate where none is allowed"

and ebv_of env e = let f = compile env e in fun s -> try S.ebv (let t = f s in B.long env.d.b t; t) with S.Error _ -> false

(* ---- patterns ---- *)

and place env (n : node) : D.place =
  match n with
  | Var v -> (
    let i = var_index env v in
    match env.fixed with
    | Some f when i >= 0 && f.(i) <> None -> D.C (Option.get f.(i))
    | _ -> D.V i)
  | Const t -> D.C (D.resolve env.d t)
  | Blank l -> D.V (var_index env ("_:" ^ l))

and eval env (gs : D.gkey list) (a : alg) : sol list =
  let env = if env.gs == gs then env else { env with gs } in
  D.check_time env.d;
  let b = env.d.b in
  let before = b.held in
  let r =
    match a with
    | Bgp ts -> D.bgp env.d gs env.nv (List.map (fun (t : triple) -> { D.ps = place env t.s; pp = place env t.p; po = place env t.o }) ts)
    | Path (s, p, o) -> path env gs s p o
    | Join (l, r) -> join env gs l r
    | Leftjoin (l, r, e) -> leftjoin env gs l r e
    | Afilter (es, Bgp ts) when langs_of env es <> [] ->
      (* lang(?x) = "tag" pushed into the basic graph pattern's questions; the filter still applies *)
      let rows = D.bgp ~langs:(langs_of env es) env.d gs env.nv (List.map (fun (t : triple) -> { D.ps = place env t.s; pp = place env t.p; po = place env t.o }) ts) in
      kept_of env before (List.length rows) (keep_all env es rows)
    | Afilter (es, a) ->
      let rows = eval env gs a in
      kept_of env before (List.length rows) (keep_all env es rows)
    | Aunion (a, b) ->
      let x = eval env gs a in
      let y = eval env gs b in
      check env (List.length x + List.length y);
      x @ y
    | Agraph (n, a) -> graph env gs n a
    | Extend _ ->
      (* consecutive Extends (SELECT's expressions) in one pass a row: BNODE(str) is one blank node a solution *)
      let rec flat acc = function Extend (a, v, e) -> flat ((v, e) :: acc) a | a -> a, acc in
      let a, exts = flat [] a in
      let rows = eval env gs a in
      let fs = List.map (fun (v, e) -> var_index env v, compile env e) exts in
      let o = out () in
      List.iter
        (fun s ->
          if Hashtbl.length env.fctx.bnodes > 0 then Hashtbl.reset env.fctx.bnodes;
          let s' = Array.copy s in
          push env o s';
          List.iter (fun (i, f) -> match value b f s' with None -> () | t -> s'.(i) <- t) fs)
        rows;
      drop env o.n;
      List.rev o.rows
    | Aminus (l, r) ->
      let x = eval env gs l in
      let y = eval env gs r in
      kept_of env before (List.length x + List.length y)
      @@ List.filter
        (fun s ->
          not (List.exists (fun t -> B.work b 1; compatible s t && (let shared = ref false in Array.iteri (fun i v -> if v <> None && t.(i) <> None then shared := true) s; !shared)) y))
        x
    | Table (vs, rows) ->
      let idx = List.map (var_index env) vs in
      let o = out () in
      List.iter
        (fun row ->
          let s = Array.make env.nv None in
          List.iter2 (fun i v -> if i >= 0 then s.(i) <- Option.map (D.resolve env.d) v) idx row;
          if (match env.fixed with Some f -> compatible s f | None -> true) then push env o s)
        rows;
      List.rev o.rows
    | Aservice (n, a, silent, text) -> service env gs n a silent text
    | Agroup (keys, aggs, a) -> group env gs keys aggs a
    | Project (a, vs) ->
      let rows = eval env gs a in
      let keep = Array.make env.nv false in
      List.iter (fun v -> let i = var_index env v in if i >= 0 then keep.(i) <- true) vs;
      let o = out () in
      List.iter (fun s -> push env o (Array.mapi (fun i x -> if keep.(i) then x else None) s)) rows;
      drop env o.n;
      settle env before o.rows;
      List.rev o.rows
    | Distinct a | Reduced a ->
      let rows = eval env gs a in
      let l = dedup b rows in
      kept_of env before (List.length rows) l
    | Orderby (a, conds) ->
      let rows = eval env gs a in
      let fs = List.map (fun (desc, e) -> desc, compile env e) conds in
      let held = b.held in
      let size = 48 + (24 * List.length fs) in
      let keyed = List.map (fun s -> B.hold b size; B.work b 1; List.map (fun (_, f) -> value b f s) fs, s) rows in
      let resolve t = D.out env.d t in
      let cmp (ka, _) (kb, _) =
        let rec go ks1 ks2 fs =
          match ks1, ks2, fs with
          | x :: r1, y :: r2, (desc, _) :: rf ->
            (match x with Some t -> B.long b t | None -> ());
            (match y with Some t -> B.long b t | None -> ());
            let c = S.order resolve x y in
            if c <> 0 then (if desc then -c else c) else go r1 r2 rf
          | _ -> 0
        in
        go ka kb fs
      in
      let l = List.map snd (sorted b cmp keyed) in
      b.held <- held;
      l
    | Slice (a, off, lim) ->
      let rows = eval env gs a in
      let rec drop k l = if k <= 0 then l else match l with [] -> [] | _ :: r -> drop (k - 1) r in
      let[@tail_mod_cons] rec take k l = if k <= 0 then [] else match l with [] -> [] | x :: r -> x :: take (k - 1) r in
      let l = drop off rows in
      kept_of env before (List.length rows) (match lim with Some k -> take k l | None -> l)
  in
  check env (List.length r);
  r

(* what a step kept [l] of the [n] solutions it read: the others given back *)
and kept_of env before n l =
  let k = List.length l in
  if k < n then (drop env (n - k); if 4 * k <= n then settle env before l);
  l

and keep_all env es rows =
  let fs = List.map (ebv_of env) es in
  sift env (fun s -> List.for_all (fun f -> f s) fs) rows

(* a pattern a bind join may ask with the left side's values in place: a BGP, a path with no zero-length step (a
   zero-length path from a constant would match the constant itself, outside the graph) *)
(* the filters [lang(?x) = "tag"] (either side), conjuncts of the filter's list: (x's index, tag); a tag of BCP 47's
   characters only, x not fixed *)
and langs_of env es =
  let rec conj acc = function
    | Eand (a, b) -> conj (conj acc a) b
    | Ecmp (`Eq, Ecall ("LANG", [ Evar v ]), Econst (S.Lit { lex; lang = ""; dt })) | Ecmp (`Eq, Econst (S.Lit { lex; lang = ""; dt }), Ecall ("LANG", [ Evar v ]))
      when dt = S.xsd_string && Cepheus_rdf_base.Rdf_kinds.tag_ok lex ->
      let i = var_index env v in
      let fixed = match env.fixed with Some f -> i >= 0 && f.(i) <> None | None -> false in
      if i >= 0 && not fixed then (i, lex) :: acc else acc
    | _ -> acc
  in
  List.fold_left conj [] es

and is_lookup = function Bgp _ -> true | Path (_, p, _) -> zero_free p | Join (a, b) -> is_lookup a && is_lookup b | _ -> false

and zero_free = function
  | Link _ | Neg _ -> true
  | Inv p | Plus p -> zero_free p
  | Seq (a, b) -> zero_free a || zero_free b
  | Alt (a, b) -> zero_free a && zero_free b
  | Star _ | Opt _ -> false

(* the right side asked once for each left solution, its values in place *)
and bound_each env gs (l : sol list) (r : alg) (f : sol -> sol list -> unit) =
  List.iter
    (fun s ->
      let fixed = match env.fixed with Some x -> merge s x | None -> s in
      let rows = eval { env with fixed = Some fixed } gs r in
      f s rows;
      drop env (List.length rows))
    l

and join env gs l r =
  let before = env.d.b.held in
  let left = eval env gs l in
  if left = [] then []
  else begin
    let o = out () in
    let read = ref (List.length left) in
    let per_row = match r with Aservice (Var _, _, _, _) -> true | _ -> false in
    if per_row || (is_lookup r && List.length left <= env.limits.bind_join) then bound_each env gs left r (fun a rows -> List.iter (fun t -> push env o (merge a t)) rows)
    else begin
      let right = eval env gs r in
      let m = env.d.b.held in
      join_lists env left right (fun a t -> push env o (merge a t));
      (* the table is dropped, and the right side *)
      env.d.b.held <- m + (o.n * B.row_bytes env.nv);
      drop env (List.length right);
      read := !read + List.length right
    end;
    drop env (List.length left);
    if 4 * o.n <= !read then settle env before o.rows;
    List.rev o.rows
  end

and leftjoin env gs l r e =
  let left = eval env gs l in
  if left = [] then []
  else begin
    let b = env.d.b in
    let ok = match e with Some e -> (let f = ebv_of env e in fun s -> let m = b.held in let r = f s in b.held <- m; r) | None -> fun _ -> true in
    let o = out () in
    let each s rows =
      let any = ref false in
      List.iter (fun t -> B.work b 1; if compatible s t then (let m = merge s t in if ok m then (any := true; push env o m))) rows;
      if not !any then push env o s
    in
    if is_lookup r && List.length left <= env.limits.bind_join then bound_each env gs left r each
    else begin
      let right = eval env gs r in
      let m = b.held in
      let keys = shared_keys env left right in
      let lookup = if keys = [] then fun _ -> right else hashed env keys right in
      List.iter (fun s -> each s (lookup s)) left;
      b.held <- m + (o.n * B.row_bytes env.nv);
      drop env (List.length right)
    end;
    drop env (List.length left);
    List.rev o.rows
  end

and named_graphs env = match env.ds.named with Some l -> l | None -> D.named_graphs env.d

and graph env _gs n a =
  match place env n with
  | D.C t -> (
    match D.key_of_term env.d t with
    | Some (Some g) when List.mem g (named_graphs env) -> eval env [ Some g ] a
    | _ -> [])
  | D.V i ->
    let o = out () in
    List.iter
      (fun g ->
        let gt = D.graph_name env.d g in
        let rows = eval env [ Some g ] a in
        List.iter
          (fun s -> match s.(i) with Some t when t <> gt -> () | Some _ -> push env o s | None -> let s' = Array.copy s in s'.(i) <- Some gt; push env o s')
          rows;
        drop env (List.length rows))
      (named_graphs env);
    List.rev o.rows

and service env gs n a silent text =
  let fail m = if silent then (B.hold env.d.b (B.row_bytes env.nv); [ Array.make env.nv None ]) else raise (S.Error m) in
  match place env n, env.service with
  | D.C t, Some ask -> (
    match D.iri_of env.d t with
    | None -> fail "SERVICE of no IRI"
    | Some iri -> (
      let vs = List.filter (fun v -> var_index env v >= 0) (in_scope a) in
      match ask iri text vs with
      | Ok (cols, rows) ->
        let idx = List.map (var_index env) cols in
        ignore gs;
        let o = out () in
        List.iter
          (fun row ->
            let s = Array.make env.nv None in
            List.iter2 (fun i v -> if i >= 0 then s.(i) <- Option.map (D.resolve env.d) v) idx row;
            B.hold env.d.b (Array.fold_left (fun n t -> n + B.opt_bytes t) 0 s);
            push env o s)
          rows;
        List.rev o.rows
      | Error m -> fail m))
  | D.C _, None -> fail "SERVICE is off on this server (its endpoints must be allowed)"
  | D.V _, _ -> fail "SERVICE with a variable endpoint is not taken"

(* ---- property paths (18.5: ALP) ---- *)

and path env gs s p o =
  let ps = place env s and po = place env o in
  let x = match ps with D.C t -> Some t | D.V _ -> None in
  let y = match po with D.C t -> Some t | D.V _ -> None in
  let before = env.d.b.held in
  let pairs = eval_path env gs p x y in
  let o = out () in
  List.iter
    (fun (a, b) ->
      let sol = Array.make env.nv None in
      let ok = ref true in
      let bind pl t = match pl with D.V i -> (match sol.(i) with None -> sol.(i) <- Some t | Some u -> if u <> t then ok := false) | D.C c -> if c <> t then ok := false in
      bind ps a; bind po b;
      if !ok then push env o sol)
    pairs;
  env.d.b.held <- env.d.b.held - (B.pair_bytes * List.length pairs);
  if 4 * o.n <= List.length pairs then settle env before o.rows;
  List.rev o.rows

(* the (start, end) pairs of a path, the given ends in place *)
and eval_path env gs (p : Sparql_ast.path) (x : S.t option) (y : S.t option) : (S.t * S.t) list =
  let b = env.d.b in
  let before = b.held in
  let l = path_pairs env gs p x y in
  (* what the path's own steps held is given back: its pairs are held, with their terms *)
  if B.bounded b then b.held <- min b.held (List.fold_left (fun n (s, o) -> B.work b 1; n + B.pair_bytes + B.term_bytes s + B.term_bytes o) before l);
  l

and path_pairs env gs p x y =
  let d = env.d in
  let b = d.b in
  (* a pair made, its terms held where they were made *)
  let pair s o = B.hold b B.pair_bytes; B.work b 1; s, o in
  match p with
  | Link i ->
    let out = ref [] and n = ref 0 in
    D.triples d gs ?s:x ~p:(D.resolve d (S.Iri i)) ?o:y (fun s _ o -> B.hold b (B.term_bytes o); out := pair s o :: !out; incr n; if !n land 4095 = 0 then check env !n);
    List.rev !out
  | Inv q -> List.map (fun (s, o) -> pair o s) (eval_path env gs q y x)
  | Seq (first, second) -> (
    match x, y with
    | _, Some _ when x = None ->
      let right = eval_path env gs second None y in
      List.concat_map (fun (m, e) -> List.map (fun (s, _) -> pair s e) (eval_path env gs first None (Some m))) right
    | _ ->
      let left = eval_path env gs first x None in
      List.concat_map (fun (s, m) -> List.map (fun (_, e) -> pair s e) (eval_path env gs second (Some m) y)) left)
  | Alt (p, q) ->
    let l = eval_path env gs p x y in
    let r = eval_path env gs q x y in
    l @ r
  | Neg set ->
    let fwd = List.filter_map (fun (inv, i) -> if inv then None else Some i) set in
    let bwd = List.filter_map (fun (inv, i) -> if inv then Some i else None) set in
    let out = ref [] in
    let not_in l pt = match D.iri_of d pt with Some i -> not (List.mem i l) | None -> true in
    if fwd <> [] || bwd = [] then D.triples d gs ?s:x ?o:y (fun s pt o -> if not_in fwd pt then (B.hold b (B.term_bytes o); out := pair s o :: !out));
    if bwd <> [] then D.triples d gs ?s:y ?o:x (fun s pt o -> if not_in bwd pt then (B.hold b (B.term_bytes o); out := pair o s :: !out));
    List.rev !out
  | Opt q ->
    let zero = zero_pairs env gs x y in
    let one = eval_path env gs q x y in
    dedup b (zero @ one)
  | Star q -> closure env gs q x y ~zero:true
  | Plus q -> closure env gs q x y ~zero:false

(* the zero-length pairs: a given end with itself (even outside the graph), else every node of the graphs *)
and zero_pairs env gs x y =
  match x, y with
  | Some a, Some b -> if a = b then [ a, a ] else []
  | Some a, None | None, Some a -> [ a, a ]
  | None, None -> List.map (fun n -> B.hold env.d.b B.pair_bytes; n, n) (nodes env gs)

and nodes env gs =
  let h = Hashtbl.create 1024 and out = ref [] in
  let add t = if not (Hashtbl.mem h t) then (B.hold env.d.b (B.entry_bytes + 48 + B.term_bytes t); Hashtbl.replace h t (); out := t :: !out) in
  D.triples env.d gs (fun s _ o -> add s; add o);
  List.rev !out

(* p* and p+ from each start: the nodes reached, each once (ALP) *)
and closure env gs q x y ~zero =
  let b = env.d.b in
  let reach start forward =
    let seen = Hashtbl.create 64 and out = ref [] and frontier = ref [ start ] in
    if zero then (Hashtbl.replace seen start (); out := start :: !out);
    let count = ref 0 in
    while !frontier <> [] do
      D.check_time env.d;
      let next = ref [] in
      List.iter
        (fun n ->
          let mark = b.held in
          let step = if forward then eval_path env gs q (Some n) None else List.map (fun (a, b) -> b, a) (eval_path env gs q None (Some n)) in
          let fresh = ref 0 in
          List.iter
            (fun (_, m) ->
              B.work b 1;
              if not (Hashtbl.mem seen m) then begin
                B.hold b (B.entry_bytes + 72 + B.term_bytes m);
                fresh := !fresh + B.entry_bytes + 72 + B.term_bytes m;
                Hashtbl.replace seen m ();
                out := m :: !out;
                next := m :: !next;
                incr count;
                if !count > env.limits.max_path_nodes then raise (Limit "a path past its bound of nodes")
              end)
            step;
          b.held <- mark + !fresh)
        !frontier;
      frontier := List.rev !next
    done;
    List.rev !out
  in
  match x, y with
  | Some s, Some e -> if List.mem e (reach s true) then [ s, e ] else []
  | Some a, None -> List.map (fun m -> a, m) (reach a true)
  | None, Some b -> List.map (fun m -> m, b) (reach b false)
  | None, None ->
    let starts = if zero then nodes env gs else List.sort_uniq (fun a c -> B.work b 1; compare a c) (List.map fst (eval_path env gs q None None)) in
    (* every start's reach: their pairs counted as they come, within the bound of a step *)
    let total = ref 0 in
    List.concat_map
      (fun a ->
        let mark = b.held in
        let r = reach a true in
        b.held <- mark;
        total := !total + List.length r;
        check env !total;
        List.map (fun m -> B.hold b B.pair_bytes; a, m) r)
      starts

(* ---- groups and aggregates (18.5.1) ---- *)

and group env gs keys aggs a =
  let b = env.d.b in
  let before = b.held in
  let rows = eval env gs a in
  let kf = List.map (fun (e, v) -> compile env e, Option.map (var_index env) v, (match e with Evar x -> Some (var_index env x) | _ -> None)) keys in
  let groups : (S.t option list, sol list ref) Hashtbl.t = Hashtbl.create 64 and order = ref [] in
  let size = B.entry_bytes + 48 + (24 * List.length keys) in
  List.iter
    (fun s ->
      B.work b 1;
      let m = b.held in
      let k = List.map (fun (f, _, _) -> value b f s) kf in
      match Hashtbl.find_opt groups k with
      | Some l -> b.held <- m; B.hold b 48; l := s :: !l
      | None -> B.hold b (size + 48); Hashtbl.replace groups k (ref [ s ]); order := k :: !order)
    rows;
  (* no GROUP BY: one group, even of no rows *)
  if keys = [] && Hashtbl.length groups = 0 then (Hashtbl.replace groups [] (ref []); order := [ [] ]);
  let af = List.map (fun (v, e) -> var_index env v, e) aggs in
  let o = out () in
  List.iter
    (fun k ->
      let members = List.rev !(Hashtbl.find groups k) in
      let s = Array.make env.nv None in
      List.iter2 (fun (_, bind, plain) key -> (match bind with Some i when i >= 0 -> s.(i) <- key | _ -> ()); match plain with Some i when i >= 0 -> s.(i) <- key | _ -> ()) kf k;
      List.iter (fun (i, e) -> if i >= 0 then s.(i) <- aggregate env e members) af;
      push env o s)
    (List.rev !order);
  settle env before o.rows;
  List.rev o.rows

(* an aggregate of a group: its value alone is held once it is made *)
and aggregate env e members =
  let b = env.d.b in
  let m = b.held in
  let r = aggregated env e members in
  b.held <- m + min (b.held - m) (B.opt_bytes r);
  r

and aggregated env e members =
  let b = env.d.b in
  match e with
  | Eagg (fn, distinct, arg, sep) -> (
    let values =
      match arg with
      | None -> B.hold b (24 * List.length members); List.map (fun _ -> None) members
      | Some e ->
        let f = compile env e in
        List.map (fun s -> B.hold b 72; B.work b 1; value b f s) members
    in
    let values = if distinct then (match arg with None -> List.map (fun _ -> None) (dedup b members) | Some _ -> dedup b values) else values in
    let defined = List.filter_map (fun v -> Option.iter (B.long b) v; v) values in
    (* a sum's steps each make a number *)
    let add acc t = B.work b 1; match S.num t with Some n -> S.arith `Add acc n | None -> err "a sum of a non-number" in
    try
      match fn with
      | Count -> Some (S.int (match arg with None -> List.length values | Some _ -> List.length defined))
      | Sum ->
        if List.length defined <> List.length values then None
        else Some (S.of_num (List.fold_left add (S.I 0) defined))
      | Avg ->
        if List.length defined <> List.length values then None
        else if defined = [] then Some (S.int 0)
        else
          let sum = List.fold_left add (S.I 0) defined in
          Some (S.of_num (S.arith `Div sum (S.I (List.length defined))))
      | Min | Max -> (
        let resolve t = D.out env.d t in
        let pick a b = B.work env.d.b 4; let c = S.order resolve (Some a) (Some b) in if (fn = Min && c <= 0) || (fn = Max && c >= 0) then a else b in
        match defined with [] -> None | x :: r -> Some (List.fold_left pick x r))
      | Sample -> (match defined with x :: _ -> Some x | [] -> None)
      | Group_concat ->
        if List.length defined <> List.length values then None
        else begin
          let parts = List.map (fun t -> match t with S.Lit l -> l | _ -> err "GROUP_CONCAT of a non-literal") defined in
          B.hold b (96 + (48 * List.length parts) + List.fold_left (fun n (l : S.lit) -> n + String.length l.lex + String.length sep) 0 parts);
          Some (S.str (String.concat sep (List.map (fun (l : S.lit) -> l.lex) parts)))
        end
    with S.Error _ -> None)
  | _ -> None
