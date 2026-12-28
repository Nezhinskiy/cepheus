(* The rules' facts against an evaluator that shares nothing with the engine: the test keeps the told facts and the rules
   itself, and computes from them the least model naively, every rule on every fact until nothing changes, stratum by
   stratum, equal things joined by union-find. After every group of random programs (transitive closures, functional
   and key properties, rules that make things the same, Nots, a count, variable properties, constraints, properties of
   one value), rules defined and undefined in the same groups as facts, in memory and on a disk reopened, the database
   must hold that model exactly, each derived fact with a proof that ends in told facts. Then its views without some
   things (Cepheus.without): the model of what is left; and two databases that differ only by what is said of the things
   left out must give the same view. First, by name, the groups that once went wrong.

     model.exe [SEEDS]          seeds 1 to SEEDS (200)
     model.exe FROM TO          those seeds, for a run in several pieces
     MODEL_TRACE=1              each group printed *)

open Cepheus
module C = Check
module S = Set.Make (struct type t = int * int * value let compare = compare end)

type model = { find : int -> int; facts : S.t }

exception Unstratified
exception Violated of string

let ok = function Ok x -> x | Error e -> failwith (message e)
let base = Schema.first_thing
let absent_ = Rules.is_absent
let vars_t = function Var x -> [ x ] | _ -> []
let vars_p (q : pattern) = vars_t q.e @ vars_t q.v @ if q.p < 0 then [ -1 - q.p ] else []

(* the property a head gives: -1 none (Never), -2 any *)
let head (r : rule) = match r.head with Never -> -1 | Give h -> if h.p < 0 then -2 else if Rules.is_agg h.p then snd (Rules.agg_of h.p) else h.p

(* ---- the evaluator ---- *)

(* The least model of [told] under [rules]; [one p]: p takes one value a thing, [uniq]: one thing
   alone has a value of it (the things of a class are one, as values and as holders). [view]: a view, in which nothing is
   refused: where a rule gives a second value, what is told stays and the rules give nothing ([left]). Raises [Unstratified] or [Violated] *)
let rec eval ?(one = fun _ -> false) ?(uniq = -1) ?(view = false) ?(cls = Fun.id) ?(left = []) (rules : rule list) (told : S.t) : model =
  let joined = Hashtbl.create 16 in
  let rec find x = match Hashtbl.find_opt joined x with None -> x | Some y -> find y in
  let value = function Link t -> Link (find t) | x -> x in
  let facts = ref told in
  let rewrite () = facts := S.map (fun (e, p, v) -> find e, p, value v) !facts in
  (* the strata, by property *)
  let level = Hashtbl.create 16 in
  let get p = Option.value (Hashtbl.find_opt level p) ~default:0 in
  let joins = List.exists (fun r -> head r = Schema.p_same) rules in
  let props = ref [] in
  let see p = if p >= 0 && not (List.mem p !props) then props := p :: !props in
  let read (q : pattern) = if absent_ q.p then snd (Rules.absent_of q.p) else q.p in
  List.iter (fun (r : rule) -> see (head r); List.iter (fun q -> see (read q)) r.where) rules;
  S.iter (fun (_, p, _) -> see p) told;
  let changed = ref true and rounds = ref 0 in
  while !changed do
    changed := false;
    incr rounds;
    if !rounds > 60 then raise Unstratified;
    let up p s = if get p < s then (Hashtbl.replace level p s; changed := true) in
    if joins then List.iter (fun p -> up p (get Schema.p_same)) !props;
    List.iter
      (fun (r : rule) ->
        let agg = match r.head with Give h -> h.p >= 0 && Rules.is_agg h.p | Never -> false in
        let needs =
          List.fold_left
            (fun a (q : pattern) ->
              if q.p < 0 then List.fold_left (fun a p -> max a (get p)) a !props
              else if absent_ q.p then max a (1 + get (read q))
              else max a (get q.p + if agg then 1 else 0))
            0 r.where
        in
        match head r with -1 -> () | -2 -> List.iter (fun p -> up p needs) !props | p -> up p needs)
      rules
  done;
  (* the rows of a rule's variables *)
  let answers (r : rule) =
    let by = Hashtbl.create 16 in
    S.iter (fun ((_, p, _) as f) -> Hashtbl.add by p f) !facts;
    let nots, pos = List.partition (fun (q : pattern) -> absent_ q.p) r.where in
    let groups = List.sort_uniq compare (List.map (fun (q : pattern) -> fst (Rules.absent_of q.p)) nots) in
    let rec go env pats k =
      match pats with
      | [] -> k env
      | (q : pattern) :: rest ->
        let bind env t x =
          match t with
          | Var i -> (match List.assoc_opt i env with Some y -> if y = x then Some env else None | None -> Some ((i, x) :: env))
          | Thing t -> if Link (find t) = x then Some env else None
          | Val y -> if value y = x then Some env else None
        in
        let ( let* ) o f = match o with Some x -> f x | None -> () in
        let each (e, p, x) =
          let* env = bind env q.e (Link e) in
          let* env = bind env q.v x in
          let* env = if q.p < 0 then bind env (Var (-1 - q.p)) (Link p) else Some env in
          go env rest k
        in
        if q.p >= 0 then List.iter each (Hashtbl.find_all by (read q)) else S.iter (fun ((_, p, _) as f) -> if p >= Schema.first_prop then each f) !facts
    in
    let rows = ref [] in
    go [] pos (fun env ->
        let holds k = let found = ref false in go env (List.filter (fun (q : pattern) -> fst (Rules.absent_of q.p) = k) nots) (fun _ -> found := true); !found in
        if not (List.exists holds groups) then rows := List.sort compare env :: !rows);
    List.sort_uniq compare !rows
  in
  let term env = function Var i -> List.assoc i env | Thing t -> Link (find t) | Val x -> value x in
  let add ((e, p, _) as f) again =
    if not (List.mem (cls e, p) left || S.mem f !facts) then (facts := S.add f !facts; again := true)
  in
  rewrite ();
  for s = 0 to List.fold_left (fun a p -> max a (get p)) (get Schema.p_same) !props do
    let mine = List.filter (fun r -> (head r >= 0 && get (head r) = s) || head r = -2) rules in
    let again = ref true in
    while !again do
      again := false;
      List.iter
        (fun (r : rule) ->
          match r.head with
          | Never -> ()
          | Give h when h.p = Schema.p_same ->
            List.iter
              (fun env ->
                match term env h.e, term env h.v with
                | Link a, Link b ->
                  let a = find a and b = find b in
                  if a <> b then (Hashtbl.replace joined (max a b) (min a b); again := true; rewrite ())
                | _ -> ())
              (answers r)
          | Give h when h.p >= 0 && Rules.is_agg h.p ->
            let count = Hashtbl.create 8 in
            List.iter
              (fun env -> match term env h.e with Link e -> Hashtbl.replace count e (1 + Option.value (Hashtbl.find_opt count e) ~default:0) | _ -> ())
              (answers r);
            Hashtbl.iter (fun e n -> add (e, snd (Rules.agg_of h.p), Int n) again) count
          | Give h ->
            List.iter
              (fun env ->
                match term env h.e, if h.p >= 0 then Link h.p else List.assoc (-1 - h.p) env with
                | Link e, Link p -> add (e, p, term env h.v) again
                | _ -> ())
              (answers r))
        mine
    done
  done;
  if not view then List.iter (fun (r : rule) -> if r.head = Never && answers r <> [] then raise (Violated r.name)) rules;
  (* a second value of a property that takes one: refused; in a view, what is told stays, and the rules give the class
     nothing of that property: again from what is told, over classes that no longer change ([cls]) *)
  let said = S.map (fun (e, p, x) -> find e, p, value x) told in
  let second = S.filter (fun (e, p, x) -> one p && S.exists (fun (e', p', x') -> e' = e && p' = p && x' <> x) !facts) !facts in
  if (not view) && not (S.is_empty second) then raise (Violated "one value")
  else if S.exists (fun (e, p, x) -> p = uniq && S.exists (fun (e', p', x') -> e' <> e && p' = p && x' = x) !facts) !facts then raise (Violated "one holder")
  else begin
    let up = Hashtbl.create 8 in
    let rec root x = match Hashtbl.find_opt up x with Some y -> root y | None -> x in
    let join x y = let x = root x and y = root y in if x <> y then Hashtbl.replace up (max x y) (min x y) in
    let things = List.sort_uniq compare (List.concat_map (fun (e, _, x) -> e :: (match x with Link t -> [ t ] | _ -> [])) (S.elements told)) in
    List.iter (fun x -> join (cls x) (find x); join x (find x)) things;
    let now = List.sort_uniq compare (List.map (fun (e, p) -> root e, p) (List.map (fun (e, p, _) -> e, p) (S.elements (S.diff second said)) @ left)) in
    if now = [] || (now = left && List.for_all (fun x -> cls x = cls (find x)) things) then { find; facts = !facts }
    else eval ~one ~view ~cls:root ~left:now rules told
  end

(* ---- the engine's facts, compared ---- *)

let raw (v : view) =
  let l = ref [] in
  for e = base to Store.max_thing v do
    Store.iter_facts v e (fun p w -> match Schema.find v.schema p with Some d -> l := ((e, p, Store.value v d.typ w), Store.state v e p w) :: !l | None -> ())
  done;
  List.sort compare !l

let text v (e, p, x) =
  Printf.sprintf "[%d %s %s]" (e - base) (match describe v p with Some d -> d.name | None -> string_of_int p)
    (match x with Link t when t >= base -> "#" ^ string_of_int (t - base) | x -> Value.to_string x)

let show v l = String.concat " " (List.filteri (fun i _ -> i < 8) (List.map (text v) l))

(* what is wrong in view [v], whose rules are [rules] and told facts [told], over [things] things *)
let diff ?(one = fun _ -> false) ?(uniq = -1) ?(view = false) (v : view) (rules : rule list) (told : S.t) things =
  let errs = ref [] in
  let err fmt = Printf.ksprintf (fun s -> errs := s :: !errs) fmt in
  (match eval ~one ~uniq ~view rules told with
   | exception Unstratified -> () (* the engine's strata are finer: by property and value *)
   | exception Violated r -> err "%s broken, yet accepted" r
   | m ->
     let r = raw v in
     if not (S.equal (S.of_list (List.filter_map (fun (f, s) -> if s = 1 then Some f else None) r)) told) then err "the told facts differ";
     let all = List.init things (fun i -> base + i) and rep = Query.rep v in
     List.iter
       (fun a ->
         List.iter
           (fun b -> if a < b && (rep a = rep b) <> (m.find a = m.find b) then err "%d and %d the same in %s only" (a - base) (b - base) (if rep a = rep b then "the engine" else "the model"))
           all)
       all;
     let meant (e, p, x) = m.find e, p, match x with Link t -> Link (m.find t) | x -> x in
     let got = S.of_list (List.filter_map (fun (((_, p, _) as f), _) -> if p = Schema.p_same then None else Some (meant f)) r) in
     let more = S.elements (S.diff got m.facts) and less = S.elements (S.diff m.facts got) in
     if more <> [] then err "too many: %s" (show v more);
     if less <> [] then err "missing: %s" (show v less);
     (* a link of one value is read once, as its class's representative, whichever of the class was written *)
     List.iter
       (fun e ->
         List.iter
           (fun p ->
             if one p then begin
               let want = List.filter_map (fun (a, q, x) -> if a = m.find e && q = p then Some (match x with Link t when t >= base -> Link (rep t) | x -> x) else None) (S.elements m.facts) in
               let rows = List.map (fun a -> a.(0)) (ok (find v { vars = 1; where = [ { e = Thing e; p; v = Var 0 } ]; ranges = [] })) in
               let got = List.filter_map (fun (q, x) -> if q = p then Some x else None) (get v e) in
               if (not view || List.length want = 1) && not (values v e p = want && got = want && rows = want) then
                 err "%d reads %s of %d, and not %s" (e - base) (String.concat "," (List.map Value.to_string (values v e p @ got @ rows))) p (String.concat "," (List.map Value.to_string want))
             end)
           (List.sort_uniq compare (List.map (fun ((_, p, _), _) -> p) r)))
       all;
     (* a question reads the representatives' facts: all of them there *)
     let props = List.sort_uniq compare (List.map (fun (_, p, _) -> p) (S.elements m.facts) @ List.map (fun ((_, p, _), _) -> p) r) in
     List.iter
       (fun p ->
         if p <> Schema.p_same then begin
           let rows = ok (find v { vars = 2; where = [ { e = Var 0; p; v = Var 1 } ]; ranges = [] }) in
           let rows = S.of_list (List.filter_map (fun a -> match a.(0) with Link e -> Some (e, p, a.(1)) | _ -> None) rows) in
           let want = S.map (fun (e, p, x) -> rep e, p, match x with Link t when t >= base -> Link (rep t) | x -> x) (S.filter (fun (_, q, _) -> q = p) m.facts) in
           if not (S.subset want rows) then err "a question misses %s" (show v (S.elements (S.diff want rows)));
           if not (S.subset (S.map meant rows) m.facts) then err "a question gives more of %d" p
         end)
       props;
     List.iter
       (fun (((e, p, x) as f), s) ->
         if s = 2 && p <> Schema.p_same then begin
           if rep e <> e || (match x with Link t when t >= base -> rep t <> t | _ -> false) then err "derived of a thing that is not its own representative: %s" (text v f);
           let rec proved = function
             | Given { e; p; v = x } -> (match Store.word v x with Some w -> Store.state v e p w = 1 | None -> false)
             | By { rule; from } -> (String.starts_with ~prefix:"cepheus/" rule || List.exists (fun (r : Cepheus.rule) -> r.name = rule) rules) && List.for_all proved from
           in
           match why v e p x with
           | Some (By { rule; from }) when rule <> "" -> if not (List.for_all proved from) then err "a proof that does not end in told facts: %s" (text v f)
           | Some _ | None -> err "no proof of %s" (text v f)
           | exception ex -> err "why of %s: %s" (text v f) (Printexc.to_string ex)
         end)
       r);
  List.rev !errs

(* ---- the random programs ---- *)

type schema = { label : int; l : int array; d : int array; via : int; count : int; key : int; out : int; one : int array; uniq : int }

let n = 9 (* things *)

let setup db =
  let many name = prop ~many:true name Tlink in
  let ps =
    Array.of_list
      (ok (declare db ([ prop ~many:true "z/label" Ttext ] @ List.init 4 (fun i -> many (Printf.sprintf "l%d/x" i)) @ List.init 5 (fun i -> many (Printf.sprintf "d%d/x" i))
              @ [ many "z/via"; prop "z/count" Tint; prop ~many:true "z/key" Ttext; many "z/out"; prop "z/one" Tlink; prop "z/one2" Tlink; prop ~unique:true "z/uniq" Ttext ])))
  in
  ignore (ok (write db [ Add (ps.(13), Schema.p_outside, Bool true) ]));
  { label = ps.(0); l = Array.sub ps 1 4; d = Array.sub ps 5 5; via = ps.(10); count = ps.(11); key = ps.(12); out = ps.(13); one = [| ps.(14); ps.(15) |]; uniq = ps.(16) }

type mix = { eq : bool; nots : bool; agg : bool; var : bool; never : bool; ones : bool }

let rule r s o i : rule =
  let pick a = a.(Rng.int r (Array.length a)) and x = Var 0 and y = Var 1 and z = Var 2 in
  let given () = if o.ones && Rng.int r 3 = 0 then pick s.one else pick s.d in
  let any () = if o.ones && Rng.int r 6 = 0 then pick s.one else if Rng.int r 5 = 0 then s.out else if Rng.bool r then pick s.l else pick s.d in
  let or_thing t = if Rng.int r 8 = 0 then Thing (base + Rng.int r n) else t in
  let q e p v = { e; p; v } and same a b = Give { e = a; p = Schema.p_same; v = b } in
  let make ?(name = Printf.sprintf "r%d" i) where head = { name; vars = 0; where; ranges = []; head } in
  let rec go () =
    match Rng.int r 16 with
    | 0 | 1 -> make [ q x (any ()) y ] (Give (if Rng.bool r then q (or_thing x) (given ()) y else q y (given ()) (or_thing x)))
    | 2 | 3 -> make [ q x (any ()) y; q y (any ()) (or_thing z) ] (Give (q x (given ()) (if Rng.bool r then y else x)))
    | 4 -> let p = pick s.d in make [ q x p y; q y p z ] (Give (q x p z))
    | 5 -> let p = pick s.d in make [ q x p y ] (Give (q y p x))
    | 6 | 7 when o.eq ->
      let p = if Rng.bool r then s.key else any () in
      make ([ q x p z; q y p z ] @ if Rng.bool r then [ q x (pick s.l) y ] else []) (same x y)
    | 8 | 9 when o.eq -> let p = any () in make [ q x p y; q x p z ] (same y z)
    | 10 when o.eq -> make [ q x (any ()) y ] (same x y)
    | (6 | 7 | 11 | 12) when o.nots ->
      make
        ([ q x (any ()) y; q x (absent 0 (any ())) (or_thing (if Rng.bool r then z else y)) ]
        @ match Rng.int r 9 with 0 | 1 | 2 -> [ q y (absent 1 (any ())) x ] | 3 | 4 -> [ q z (absent 0 (any ())) y ] | _ -> [])
        (Give (q x (given ()) y))
    | 13 when o.agg -> make ~name:"count" [ q x (any ()) y ] (Give (q x (aggregate `Count s.count) (Val (Int 0))))
    | 14 when o.var -> make [ q x s.via y; q z (prop_var 1) (Var 3) ] (Give (q z (pick s.d) (if Rng.bool r then x else Var 3)))
    | 15 when o.never -> make ([ q x (any ()) y; q y (any ()) x ] @ if o.nots && Rng.bool r then [ q x (absent 0 (any ())) y ] else []) Never
    | _ -> go ()
  in
  let ru = go () in
  (* the variables numbered without a gap *)
  let used = List.sort_uniq compare (List.concat_map vars_p ru.where @ match ru.head with Give h -> vars_t h.e @ vars_t h.v | Never -> []) in
  let at x = Option.get (List.find_index (( = ) x) used) in
  let t = function Var x -> Var (at x) | t -> t in
  let q (p : pattern) = { e = t p.e; p = (if p.p < 0 then prop_var (at (-1 - p.p)) else p.p); v = t p.v } in
  { ru with vars = List.length used; where = List.map q ru.where; head = (match ru.head with Give h -> Give (q h) | Never -> Never) }

let fact r s o =
  let t () = base + Rng.int r n in
  match Rng.int r (if o.ones then 14 else 12) with
  | 0 | 1 -> t (), s.key, Text (Printf.sprintf "k%d" (Rng.int r 4))
  | 2 -> t (), s.via, Link s.l.(Rng.int r 4)
  | 3 -> t (), s.out, Link (t ())
  | 4 | 5 -> t (), s.d.(Rng.int r 5), Link (t ())
  | 12 | 13 -> t (), s.one.(Rng.int r 2), Link (t ())
  | _ -> t (), s.l.(Rng.int r 4), Link (t ())

let undefine_ops (v : view) names =
  List.concat_map
    (fun (id, (name, text)) -> if List.mem name names then [ Retract (id, Schema.p_rule, Text text); Retract (id, Schema.p_name, Text name) ] else [])
    (Schema.rules v.schema)

let labels s = List.init n (fun i -> base + i, s.label, Text (Printf.sprintf "t%d" i))
let things db s = ignore (ok (write db (List.init n (fun i -> Add (-(i + 1), s.label, Text (Printf.sprintf "t%d" i))))))
let adds = List.map (fun (e, p, x) -> Add (e, p, x))
let retracts = List.map (fun (e, p, x) -> Retract (e, p, x))

(* a database made at once: the told facts, then the rules *)
let made told rules =
  let db = fork empty in
  let s = setup db in
  things db s;
  let first = S.of_list (labels s) in
  (match adds (S.elements (S.diff told first)) @ retracts (S.elements (S.diff first told)) with [] -> () | ops -> ignore (ok (write db ops)));
  match if rules = [] then Ok [] else define db rules with Ok _ -> Ok (view db) | Error e -> Error (message e)

let contains s w = let n = String.length w in let rec go i = i + n <= String.length s && (String.sub s i n = w || go (i + 1)) in go 0
let has_eq = List.exists (fun r -> head r = Schema.p_same)
let trace = Sys.getenv_opt "MODEL_TRACE" <> None
let tally = Hashtbl.create 16
let count k = Hashtbl.replace tally k (1 + Option.value (Hashtbl.find_opt tally k) ~default:0)

(* a rule, a fact, that names one of the things [h] left out; a link of [out] names a thing of another database *)
let names_hidden ~out h (r : rule) =
  let t o = function Thing e | Val (Link e) -> (not o) && List.mem e h | _ -> false in
  let p (q : pattern) = t false q.e || t ((if absent_ q.p then snd (Rules.absent_of q.p) else q.p) = out) q.v in
  List.exists p r.where || match r.head with Give h -> p h | Never -> false

let says_hidden ~out h (e, p, x) = List.mem e h || match x with Link t -> List.mem t h && p <> out | _ -> false

(* ---- a database another version of the engine wrote ---- *)

(* the closed database [dir] given derived facts no rule gives, and robbed of some, as an engine that derives wrongly
   leaves it: a group of derived changes alone, taken as a replica takes its primary's; then its stamp (Derived) taken
   away, or one of a group before. The number of facts wrong *)
let spoil r mem dir (s : schema) =
  let e = match Engine.open_ mem dir with Ok e -> e | Error e -> failwith (Engine.message e) in
  let stamp = Derived.read mem dir in
  let v = e.working in
  let there = List.filter_map (fun ((e, p, x), st) -> if st = 2 && Rng.int r 3 = 0 then Some { Group.kind = Underived; e; p; v = x } else None) (raw v) in
  let more =
    List.filter_map
      (fun _ ->
        let a = Rng.int r n and b = Rng.int r n in
        let e, p, x = if Rng.int r 4 = 0 && a > b then base + a, Schema.p_same, Link (base + b) else base + a, s.d.(Rng.int r (Array.length s.d)), Link (base + b) in
        if Store.state v e p (match x with Link t -> t | _ -> 0) = 0 then Some { Group.kind = Derived; e; p; v = x } else None)
      (List.init (1 + Rng.int r 4) Fun.id)
    |> List.sort_uniq compare
  in
  let changes = Array.of_list (there @ more) in
  let g = { Group.n = v.group + 1; time = mem.now (); by = 0; why = ""; first_new = v.next_e; count_new = 0; changes } in
  let b = Buffer.create 256 in
  Group.encode b g;
  let l = Engine.start ~replica:true e in
  (match Engine.call l (fun q -> Apply (q, { first = g.n; count = 1; body = Buffer.to_bytes b; len = Buffer.length b })) with
   | Ok _ -> ()
   | Error e -> failwith (Engine.message e));
  Engine.stop l;
  (match stamp with Some d when Rng.bool r -> Derived.write mem dir { d with at = v.group } | _ -> mem.remove (Derived.file dir));
  Array.length changes

(* the same database opened by this engine, which corrects it by itself; its view then, and what it says of it *)
let corrected mem dir diff_of =
  match Engine.open_ mem dir with
  | Error e -> failwith (Engine.message e)
  | Ok e ->
    let l = Engine.start e in
    let refused () = List.exists (String.starts_with ~prefix:"its derived facts, written") e.notes in
    let rec wait i = if i > 0 && e.sound = 0 && not (refused ()) then (Thread.delay 0.001; wait (i - 1)) in
    wait 10_000;
    (* answered once what was written before it is durable, and seen *)
    ignore (Engine.snapshot_live l);
    let v = Atomic.get e.published in
    let left = diff_of v in
    Engine.stop l;
    left, v.group, String.concat "; " e.notes

let one_seed seed =
  let r = Rng.make seed in
  let o = { eq = Rng.bool r; nots = Rng.int r 5 < 3; agg = Rng.int r 3 = 0; var = Rng.int r 6 = 0; never = Rng.int r 6 = 0; ones = Rng.int r 3 = 0 } in
  let on_disk = Rng.int r 4 = 0 in
  let mem = Mem_disk.disk (Mem_disk.create ()) in
  let open_db () = ok (open_on mem "/db") in
  let db = ref (if on_disk then open_db () else fork empty) in
  let s = setup !db in
  things !db s;
  let one p = Array.mem p s.one in
  let told = ref (S.of_list (labels s)) and rules = ref [] and stop = ref false in
  let texts () = String.concat "\n     " (List.map (fun (r : rule) -> r.name ^ ": " ^ Rules.to_text r) !rules) in
  let fail g fmt = Printf.ksprintf (fun m -> stop := true; C.fail "seed %d, group %d: %s\n     %s" seed g m (texts ())) fmt in
  let steps = 6 + Rng.int r 14 and g = ref 0 in
  while !g < steps && not !stop do
    incr g;
    let some k l = List.filter (fun _ -> Rng.int r k = 0) l in
    let undef = if !rules <> [] && Rng.int r 4 = 0 then match Rng.int r 5 with 0 -> !rules | 1 -> List.filter (fun x -> has_eq [ x ]) !rules | _ -> some 3 !rules else [] in
    let defs = if !g = 1 || Rng.int r 4 = 0 then List.init (1 + Rng.int r (if !g = 1 then 5 else 2)) (fun _ -> rule r s o (Rng.int r 9)) else [] in
    let named l (x : rule) = List.exists (fun (y : rule) -> y.name = x.name) l in
    let defs = List.fold_left (fun a x -> if named a x || named undef x then a else x :: a) [] defs in
    let rules' = defs @ List.filter (fun x -> not (named defs x || List.memq x undef)) !rules in
    let told' = ref !told and ops = ref [] and touched = ref [] in
    let turn ((e, p, x) as f) =
      if S.mem f !told' then (told' := S.remove f !told'; ops := Retract (e, p, x) :: !ops)
      else begin
        if one p then
          S.iter (fun ((e', p', x') as f') -> if e' = e && p' = p then (told' := S.remove f' !told'; ops := Retract (e', p', x') :: !ops; touched := f' :: !touched)) !told';
        told' := S.add f !told';
        ops := Add (e, p, x) :: !ops
      end
    in
    for _ = 1 to if !g = 1 then 14 else Rng.int r 7 do
      let ((_, p, _) as f) = if Rng.bool r && !g > 1 then List.nth (S.elements !told) (Rng.int r (S.cardinal !told)) else fact r s o in
      if p <> s.label && not (List.mem f !touched) then (touched := f :: !touched; turn f)
    done;
    let v = view !db in
    (match define_ops v defs with
     | Error _ -> count "rules refused alone"
     | Ok (made, _) ->
       let gone = undefine_ops v (List.map (fun (x : rule) -> x.name) undef) and facts = List.rev !ops in
       let ops = if Rng.bool r then facts @ gone @ made else gone @ made @ facts in
       if trace then
         Printf.printf "group %d: undefined %s; defined %s; %s\n%!" !g (String.concat " " (List.map (fun (x : rule) -> x.name) undef))
           (String.concat " | " (List.map (fun (x : rule) -> x.name ^ ": " ^ Rules.to_text x) defs))
           (String.concat " " (List.map (function Add (e, p, x) -> "+" ^ text v (e, p, x) | Retract (e, p, x) -> "-" ^ text v (e, p, x) | _ -> "?") facts));
       if ops <> [] then begin
         let broken = match eval ~one rules' !told' with _ -> None | exception Violated m -> Some m | exception Unstratified -> Some "strata" in
         match write !db ops, broken with
         | Ok _, Some m when m <> "strata" -> fail !g "%s broken, yet accepted" m
         | Ok _, _ -> told := !told'; rules := rules'; count "groups"
         | Error _, Some _ -> count "groups refused, as the model"
         | Error e, None ->
           (* a value is refused only where the rules' model has two *)
           if has_eq rules' && List.exists (fun w -> contains (message e) w) [ "takes one"; "is derived"; "another thing has"; "is taken" ] then fail !g "refused, yet its model holds: %s" (message e);
           count "groups refused by the engine's own limits"
       end);
    if on_disk && Rng.int r 5 = 0 then ignore (snapshot !db);
    if on_disk && Rng.int r 5 = 0 then (close !db; db := open_db (); count "reopened");
    if not !stop then begin
      incr C.checks;
      match diff ~one (view !db) !rules !told n with [] -> () | l -> fail !g "%s" (String.concat "; " l)
    end
  done;
  if not !stop then begin
    for _ = 1 to 3 do
      let h = List.sort_uniq compare (List.init (1 + Rng.int r 3) (fun _ -> base + Rng.int r n)) in
      let outside = if Rng.bool r then Some [ s.out ] else None in
      let out = if outside = None then -1 else s.out in
      let left = S.filter (fun f -> not (says_hidden ~out h f)) !told and kept = List.filter (fun x -> not (names_hidden ~out h x)) !rules in
      let what = Printf.sprintf "the view without %s%s" (String.concat " " (List.map (fun x -> string_of_int (x - base)) h)) (if outside = None then "" else ", outside kept") in
      match without ?outside (view !db) h with
      | Error e -> fail 0 "%s refused: %s" what (message e)
      | Ok w ->
        count "views";
        incr C.checks;
        let sorted l = List.sort compare l in
        if sorted (List.map (fun (_, (n, _)) -> n) (Schema.rules w.schema)) <> sorted (List.map (fun (x : rule) -> x.name) kept) then fail 0 "%s: its rules differ" what;
        let kept = List.filter (fun (x : rule) -> x.head <> Never) kept in
        (match diff ~one ~view:true w kept left n with [] -> () | l -> fail 0 "%s: %s" what (String.concat "; " l));
        (* what is written on the view, then *)
        if Rng.bool r then begin
          let f = fork w and told = ref left in
          let ops =
            List.concat
              (List.init (1 + Rng.int r 3) (fun _ ->
                   let ((e, p, x) as f) = if Rng.bool r && not (S.is_empty !told) then List.nth (S.elements !told) (Rng.int r (S.cardinal !told)) else fact r s o in
                   if p = s.label || one p then [] else if S.mem f !told then (told := S.remove f !told; [ Retract (e, p, x) ]) else (told := S.add f !told; [ Add (e, p, x) ])))
          in
          if trace then Printf.printf "%s, written on it: %s; it held %s\n%!" what (String.concat " " (List.map (function Add (e, p, x) -> "+" ^ text w (e, p, x) | Retract (e, p, x) -> "-" ^ text w (e, p, x) | _ -> "?") ops)) (String.concat " " (List.map (fun (f, s) -> text w f ^ string_of_int s) (raw w)));
          if ops <> [] && not (List.exists (fun (x : rule) -> x.head = Never) !rules) then
            match write f ops with
            | Error _ -> count "writes on a view refused"
            | Ok _ -> count "writes on a view"; (match diff ~one ~view:true (view f) kept !told n with [] -> () | l -> fail 0 "%s, written on: %s" what (String.concat "; " l))
        end;
        (* another database, which says something else of the things left out: the same view *)
        let more = List.filter (fun ((_, p, _) as f) -> says_hidden ~out h f && not (one p)) (List.init 60 (fun _ -> fact r s o)) in
        match made (S.union left (S.of_list (List.filter (fun _ -> Rng.bool r) more))) kept with
        | Error _ -> count "other databases refused"
        | Ok other -> (
          match without ?outside other h with
          | Error e -> fail 0 "%s refused in the other database: %s" what (message e)
          | Ok w' ->
            count "views of another database";
            if raw w <> raw w' && not (has_eq kept) then
              let minus a b = show w (List.filter_map (fun x -> if List.mem x b then None else Some (fst x)) a) in
              fail 0 "%s tells two databases apart: %s | %s" what (minus (raw w) (raw w')) (minus (raw w') (raw w)))
    done
  end;
  if on_disk then close !db;
  if on_disk && not !stop then begin
    let wrong = spoil r mem "/db" s in
    count "databases spoiled";
    let left, group, notes = corrected mem "/db" (fun v -> diff ~one v !rules !told n) in
    if left <> [] then fail 0 "%d derived facts spoiled, the database opened again: %s (%s)" wrong (String.concat "; " left) notes;
    match Derived.sound (Derived.read mem "/db") ~clean:true ~group with
    | 0 -> fail 0 "a database corrected and closed has no stamp"
    | _ -> ()
  end

(* ---- the groups that once went wrong, by name ---- *)

let x = Var 0 and y = Var 1 and z = Var 2
let q e p v = { e; p; v }
let functional name p = { name; vars = 3; where = [ q x p y; q x p z ]; ranges = []; head = Give (q y Schema.p_same z) }
let key name p = { name; vars = 3; where = [ q x p z; q y p z ]; ranges = []; head = Give (q x Schema.p_same y) }
let under name p p' = { name; vars = 2; where = [ q x p y ]; ranges = []; head = Give (q x p' y) }
let transitive name p = { name; vars = 3; where = [ q x p y; q y p z ]; ranges = []; head = Give (q x p z) }
let link p a b = base + a, p, Link (base + b)

type step = { undefine : string list; define : rule list; plus : (int * int * value) list; minus : (int * int * value) list }

let step ?(undefine = []) ?(define = []) ?(plus = []) ?(minus = []) () = { undefine; define; plus; minus }

let history what (steps : schema -> step list) =
  let db = fork empty in
  let s = setup db in
  things db s;
  let one p = p = s.uniq || Array.mem p s.one in
  let told = ref (S.of_list (labels s)) and rules = ref [] in
  List.iteri
    (fun i st ->
      let v = view db in
      let ops = undefine_ops v st.undefine @ fst (ok (define_ops v st.define)) @ retracts st.minus @ adds st.plus in
      ignore (ok (write db ops));
      told := S.union (S.diff !told (S.of_list st.minus)) (S.of_list st.plus);
      rules := st.define @ List.filter (fun (r : rule) -> not (List.mem r.name st.undefine)) !rules;
      match diff ~one ~uniq:s.uniq (view db) !rules !told n with [] -> incr C.checks | l -> C.fail "%s, group %d: %s" what (i + 1) (String.concat "; " l))
    (steps s);
  s, db, !rules, !told

(* ---- An old database corrected on a disk almost full ----
   A database whose derived facts another engine wrote wrongly is opened with [room] bytes free. Whatever the room: a
   small write that this disk holds is taken after the opening, as before the engine corrected anything; a correction is
   said only once it is on the disk; one that has no room is told, by a note and by [short], and is made as soon as
   there is room, without a new opening, or at the next one. *)
let full_disk () =
  let wrong = 4000 in
  let made () =
    let sim = Sim_disk.create (Rng.make 11) in
    let disk = Sim_disk.disk sim in
    let db = ok (open_on disk "/db") in
    let s = setup db in
    things db s;
    ignore (ok (define db [ transitive "t" s.d.(4) ]));
    ignore (ok (write db (adds [ link s.d.(4) 1 4; link s.d.(4) 4 2 ])));
    close db;
    (* what another engine might have left: links of the rule's property that nothing proves *)
    let e = match Engine.open_ disk "/db" with Ok e -> e | Error e -> failwith (Engine.message e) in
    let v = e.working in
    let changes = Array.init wrong (fun i -> { Group.kind = Derived; e = base + 5; p = s.d.(4); v = Value.Link (1_000_000 + i) }) in
    let b = Buffer.create 256 in
    Group.encode b { Group.n = v.group + 1; time = 0; by = 0; why = ""; first_new = v.next_e; count_new = 0; changes };
    let l = Engine.start ~replica:true e in
    (match Engine.call l (fun q -> Apply (q, { first = v.group + 1; count = 1; body = Buffer.to_bytes b; len = Buffer.length b })) with
     | Ok _ -> ()
     | Error e -> failwith (Engine.message e));
    Engine.stop l;
    disk.remove (Derived.file "/db");
    sim, disk, s
  in
  let has what (e : Engine.t) =
    List.exists (fun n -> let k = String.length what in let rec at i = i + k <= String.length n && (String.sub n i k = what || at (i + 1)) in at 0) e.notes
  in
  let count (e : Engine.t) (s : _) = Store.count_prop (Atomic.get e.published) s.d.(4) in
  let rec until i f = f () || (i > 0 && (Thread.delay 0.001; until (i - 1) f)) in
  let opened disk = match Engine.open_ disk "/db" with Ok e -> e | Error e -> failwith (Engine.message e) in
  let corrected = ref 0 and waited = ref 0 in
  List.iter
    (fun room ->
      let sim, disk, s = made () in
      Sim_disk.set_room sim room;
      let e = opened disk in
      let l = Engine.start e in
      let ended () = has "were corrected at" e || has "until the disk has room" e || e.stopped <> None in
      C.check (until 10_000 ended) "%d bytes free: the correction ends" room;
      let write what =
        match Engine.write l (adds [ link s.d.(0) 7 8 ]) 0 what with
        | Ok _ -> C.check true "written"
        | Error m -> C.fail "%d bytes free: a small write %s is refused: %s" room what (Engine.message m)
      in
      write "after the opening";
      let said = has "were corrected at" e in
      incr (if said then corrected else waited);
      C.check (said = (count e s = 3) && said = (e.sound > 0) && said = (e.short = 0)) "%d bytes free: said %b, %d facts, sound from %d, short of %d" room said (count e s) e.sound e.short;
      if (not said) && room mod 2 = 0 then begin
        (* room made: the next tick corrects *)
        Sim_disk.set_room sim (-1);
        Engine.tidy l;
        C.check (until 10_000 (fun () -> has "were corrected at" e)) "%d bytes free, then room: corrected at a tick" room;
        C.check (count e s = 3 && e.short = 0 && e.sound > 0) "%d bytes free, then room: %d facts" room (count e s)
      end;
      Engine.stop l;
      Sim_disk.set_room sim (-1);
      let e = opened disk in
      C.check (said || room mod 2 = 0 || e.sound = 0) "%d bytes free: a correction not made is not forgotten" room;
      let l = Engine.start e in
      Engine.settle l;
      ignore (Engine.snapshot_live l);
      C.check (count e s = 3) "%d bytes free, opened again: %d facts" room (count e s);
      Engine.stop l)
    [ 2_000; 2_001; 9_000; 9_001; 20_000; 40_001; 200_000; 1_048_577; 1_200_000; 4_000_000; -1 ];
  C.check (!corrected > 1 && !waited > 5) "a disk almost full: %d corrected, %d told to wait" !corrected !waited

(* What a merge looks at: a rule that joins [n / 2] pairs, defined over [n] things, then one class taken apart, look at
   facts in proportion to [n]. A merge that read the whole group's facts made it the square of it (10 s for a rule
   defined over 60,000 things, and as much for a view without one of them). *)
let merges_look () =
  let looked n =
    let db = fork empty in
    let s = setup db in
    let things = ok (write db (List.init n (fun i -> Add (-(i + 1), s.label, Value.Text (Printf.sprintf "m%d" i))))) in
    let t i = thing things (-(i + 1)) in
    ignore (ok (write db (List.concat (List.init (n / 2) (fun i -> [ Add (t i, s.d.(0), Value.Link (t (2 * i))); Add (t i, s.d.(0), Value.Link (t ((2 * i) + 1))) ])))));
    let x = Var 0 in
    let q e p v = { e; p; v } in
    let joins = { name = "joins"; vars = 3; where = [ q x s.d.(0) (Var 1); q x s.d.(0) (Var 2) ]; ranges = []; head = Give (q (Var 1) Schema.p_same (Var 2)) } in
    let from = !Reason.merge_looked in
    ignore (ok (define db [ joins ]));
    let defined = !Reason.merge_looked - from in
    C.check (List.mem (t 7) (same (view db) (t 6))) "%d things: joined two by two" n;
    ignore (ok (without (view db) [ t 6 ]));
    defined, !Reason.merge_looked - from - defined
  in
  let d1, w1 = looked 2_000 and d2, w2 = looked 8_000 in
  C.check (d2 < 6 * d1) "a rule that joins things, defined over 2,000 then 8,000 of them: its merges look at %d, then %d facts" d1 d2;
  C.check (w2 < 6 * max w1 1000) "a view without one of them: %d, then %d" w1 w2

(* What is accepted does not depend on the order of the writes: some facts and some rules, given in several orders and
   groupings; each group is taken exactly when the model of what is told after it holds, and the facts are that
   model's; one whose groups are all taken ends as the others. *)
let any_order seed =
  let r = Rng.make seed in
  let shuffle l = List.map snd (List.sort compare (List.map (fun x -> Rng.int r 1_000_000, x) l)) in
  let empty_db () = let db = fork empty in let s = setup db in things db s; db, s in
  let _, s = empty_db () in
  let one p = p = s.uniq || Array.mem p s.one and th () = base + Rng.int r 4 in
  let once l = List.fold_left (fun a ((e, p, x) as f) -> if List.exists (fun (e', p', x') -> p' = p && ((one p && e' = e) || (p = s.uniq && (e' = e || x' = x)))) a then a else f :: a) [] l in
  let facts =
    once (List.init (4 + Rng.int r 5) (fun _ ->
        match Rng.int r 6 with
        | 0 | 1 -> th (), s.l.(0), Link (th ())
        | 2 -> th (), s.l.(1), Link (th ())
        | 3 -> th (), s.uniq, Text (Printf.sprintf "u%d" (Rng.int r 2))
        | _ -> th (), s.one.(0), Link (th ())))
    |> List.sort_uniq compare
  in
  let rules = [ under "same" s.l.(0) Schema.p_same ] @ if Rng.bool r then [ under "gives" s.l.(1) s.one.(0) ] else [] in
  let ends = ref [] in
  for k = 1 to 6 do
    let db, _ = empty_db () in
    let told = ref (S.of_list (labels s)) and had = ref [] and all = ref true in
    let give fs rs =
      let told' = S.union !told (S.of_list fs) and rules' = rs @ !had in
      let holds = match eval ~one ~uniq:s.uniq rules' told' with _ -> true | exception Violated _ -> false in
      match write db (fst (ok (define_ops (view db) rs)) @ adds fs) with
      | Ok _ -> if not holds then C.fail "order %d of seed %d: taken, yet its model does not hold" k seed; told := told'; had := rules'
      | Error e -> all := false; if holds then C.fail "order %d of seed %d: refused, yet its model holds: %s" k seed (message e)
    in
    let fs = shuffle facts and rs = shuffle rules in
    (match k with
     | 1 -> give fs rs
     | 2 -> give fs []; give [] rs
     | 3 -> give [] rs; give fs []
     | _ ->
       let steps = shuffle (List.map (fun f -> [ f ], []) fs @ List.map (fun x -> [], [ x ]) rs) in
       List.iter (fun (f, x) -> give f x) steps);
    (match diff ~one ~uniq:s.uniq (view db) !had !told n with [] -> () | l -> C.fail "order %d of seed %d: %s" k seed (String.concat "; " l));
    (* each fact taken back, one at a time: a class taken apart, where two values that were one are two again *)
    if k > 3 then
      List.iter
        (fun f ->
          if S.mem f !told then begin
            let told' = S.remove f !told in
            let holds = match eval ~one ~uniq:s.uniq !had told' with _ -> true | exception Violated _ -> false in
            match write db (retracts [ f ]) with
            | Ok _ -> if not holds then C.fail "order %d of seed %d: a fact taken back, yet the model left does not hold" k seed; told := told'; count "facts taken back"
            | Error e -> if holds then C.fail "order %d of seed %d: %s not taken back: %s" k seed (text (view db) f) (message e) else count "facts kept: two values without them"
          end)
        (shuffle facts);
    (match diff ~one ~uniq:s.uniq (view db) !had !told n with [] -> incr C.checks | l -> C.fail "order %d of seed %d, taken back: %s" k seed (String.concat "; " l));
    if !all then ends := k :: !ends
  done;
  if !ends <> [] then count "sets of facts taken in some order"

let one_class () =
  let gives s = under "gives" s.l.(1) s.one.(0) and same s = under "same" s.l.(0) Schema.p_same in
  let merge s = link s.l.(0) 0 1 in
  List.iter
    (fun k ->
      let what = Printf.sprintf "the value %d of a class of two" k in
      ignore (history (what ^ ", its class first") (fun s -> [ step ~define:[ same s ] ~plus:[ merge s ] (); step ~plus:[ link s.one.(0) 2 k ] () ]));
      ignore (history (what ^ " first") (fun s -> [ step ~plus:[ link s.one.(0) 2 k ] (); step ~define:[ same s ] ~plus:[ merge s ] () ]));
      (* another of the class given by a rule; then the class taken apart: refused, and all stays *)
      let s, db, rules, told = history (what ^ ", the other given by a rule") (fun s ->
          [ step ~define:[ same s; gives s ] ~plus:[ merge s; link s.l.(1) 2 (1 - k) ] (); step ~plus:[ link s.one.(0) 2 k ] () ]) in
      (match write db (retracts [ merge s ]) with
       | Ok _ -> C.fail "%s: the class taken apart leaves two values" what
       | Error e -> C.check (List.for_all (contains (message e)) [ Printf.sprintf "#%d" (base + 2); "z/one"; Printf.sprintf "#%d" base; Printf.sprintf "#%d" (base + 1) ]) "the refusal names the thing, the property and both values: %s" (message e));
      C.check (diff ~one:(( = ) s.one.(0)) (view db) rules told n = []) "%s: a refused group changes nothing" what;
      C.check (Result.is_error (write db (adds [ link s.one.(0) 2 5 ]))) "%s: a value of no class of it is refused" what;
      ignore (history (what ^ ", then another in its place") (fun s ->
          [ step ~define:[ same s ] ~plus:[ merge s; link s.one.(0) 2 k ] (); step ~plus:[ link s.one.(0) 2 5 ] ~minus:[ link s.one.(0) 2 k ] () ]));
      (* a unique value of a thing of a class, whichever *)
      ignore (history (what ^ ": a unique value") (fun s -> [ step ~plus:[ (base + k, s.uniq, Text "u") ] (); step ~define:[ same s ] ~plus:[ merge s ] () ])))
    [ 0; 1 ];
  (* the two told of two things of a class, all of the group's; then the values' class taken apart *)
  let s, db, _, _ = history "two things of a class, a value each of another class" (fun s ->
      [ step ~define:[ same s ] ~plus:[ merge s; link s.l.(0) 3 4; link s.one.(0) 0 3; link s.one.(0) 1 4 ] () ]) in
  C.check (Result.is_error (write db (retracts [ link s.l.(0) 3 4 ]))) "the values' class taken apart is refused";
  C.check (Result.is_ok (write db (retracts [ link s.l.(0) 0 1 ]))) "the things' class taken apart is taken: each keeps its value"

let by_name () =
  one_class ();
  (* the seed that found it: a link's value told of a class whose representative the correction of the derived facts
     chose otherwise than the writes had, refused there « a second value » *)
  one_seed 94526;
  full_disk ();
  merges_look ();
  (* a database without a stamp whose derived facts are right: nothing is written, the stamp is made *)
  let mem = Mem_disk.disk (Mem_disk.create ()) in
  let db = ok (open_on mem "/db") in
  let s = setup db in
  things db s;
  ignore (ok (define db [ transitive "t" s.d.(4) ]));
  ignore (ok (write db (adds [ link s.d.(4) 1 4; link s.d.(4) 4 2 ])));
  let before = group (view db) in
  close db;
  mem.remove (Derived.file "/db");
  let k, after, notes = corrected mem "/db" (fun v -> List.length (raw v)) in
  C.check (k > 0 && after = before) "a database of right derived facts opened without its stamp: group %d after %d (%s)" after before notes;
  C.check (Derived.sound (Derived.read mem "/db") ~clean:true ~group:after > 0) "its stamp is there after";
  (* what the stamp says, for each way the database can be found: closed or left by dying, at the stamp's group or not *)
  let st ?(engine = Derived.engine) ?(since = 3) at = Some { Derived.engine; since; at } in
  List.iter
    (fun (what, s, clean, group, want) -> C.check (Derived.sound s ~clean ~group = want) "a stamp: %s" what)
    [ "none", None, true, 9, 0; "closed where it says", st 9, true, 9, 3; "closed elsewhere: another engine wrote", st 9, true, 10, 0;
      "left open, not closed", st (-1), false, 12, 3; "left open, then closed: another engine closed it", st (-1), true, 12, 0;
      "another engine's", st ~engine:(Derived.engine + 1) 9, true, 9, 0; "of groups the database lost", st ~since:12 (-1), false, 9, 0 ];
  (* every byte of it damaged, or cut anywhere: it says nothing *)
  let kept = Disk.read_all mem (Derived.file "/db") in
  Derived.write mem "/db" { engine = Derived.engine; since = 300; at = 70_000 };
  let whole = Disk.read_all mem (Derived.file "/db") in
  let put b =
    let fd = mem.openf (Derived.file "/db") true in
    mem.pwrite fd 0 b 0 (Bytes.length b);
    mem.truncate fd (Bytes.length b);
    mem.close fd
  in
  C.check (Derived.read mem "/db" = Some { engine = Derived.engine; since = 300; at = 70_000 }) "a stamp written and read";
  for i = 0 to Bytes.length whole - 1 do
    put (Bytes.sub whole 0 i);
    C.check (Derived.read mem "/db" = None) "a stamp cut at %d" i;
    let b = Bytes.copy whole in
    Bytes.set_uint8 b i (Bytes.get_uint8 b i lxor 4);
    put b;
    C.check (Derived.read mem "/db" = None) "a stamp's byte %d damaged" i
  done;
  put kept;
  (* groups taken from an engine that knows no stamp (a peer of an older protocol): the stamp stands no more *)
  let e = match Engine.open_ mem "/db" with Ok e -> e | Error e -> failwith (Engine.message e) in
  let l = Engine.start ~replica:true e in
  C.check (e.sound > 0) "the database is this engine's";
  Engine.unsound l;
  Engine.stop l;
  C.check (Derived.sound (Derived.read mem "/db") ~clean:true ~group:after = 0) "an older engine's groups: the stamp stands no more";
  let run what steps = ignore (history what steps) in
  (* a rule taken away beside a transitive property *)
  let over s = step ~define:[ transitive "t" s.d.(4); under "u" s.l.(2) s.d.(4) ] ~plus:[ link s.d.(4) 1 4; link s.l.(2) 8 6 ] () in
  run "a rule removed and a fact retracted, one group" (fun s -> [ over s; step ~undefine:[ "u" ] ~minus:[ link s.d.(4) 1 4 ] () ]);
  run "the same, two groups" (fun s -> [ over s; step ~undefine:[ "u" ] (); step ~minus:[ link s.d.(4) 1 4 ] () ]);
  run "a rule removed with its fact" (fun s -> [ over s; step ~undefine:[ "u" ] ~minus:[ link s.l.(2) 8 6 ] () ]);
  (* classes of equal things taken apart *)
  let four s = [ link s.l.(0) 5 4; link s.l.(0) 7 1; link s.l.(0) 1 2; link s.l.(0) 7 5 ] in
  run "a functional property, one value retracted" (fun s -> [ step ~define:[ functional "f" s.l.(0) ] ~plus:(four s) (); step ~minus:[ link s.l.(0) 7 5 ] () ]);
  let facts s = [ link s.l.(0) 3 6; link s.l.(0) 1 4; link s.l.(0) 7 3; link s.d.(3) 6 7; link s.l.(0) 3 1 ] in
  let both s = [ functional "f" s.l.(0); { (under "s" s.d.(3) Schema.p_same) with name = "s" } ] in
  let last s = step ~minus:[ link s.l.(0) 3 6 ] () in
  run "two rules of equality, the second defined after" (fun s ->
      [ step ~define:[ List.hd (both s) ] ~plus:(facts s) (); step ~define:(List.tl (both s)) (); last s ]);
  run "two rules of equality, then the facts" (fun s -> [ step ~define:(both s) (); step ~plus:(facts s) (); last s ]);
  run "the facts, then two rules of equality" (fun s -> [ step ~plus:(facts s) (); step ~define:(both s) (); last s ]);
  run "a key's rule removed beside a functional property" (fun s ->
      [ step ~define:[ key "k" s.key; functional "f" s.d.(2) ] ~plus:[ link s.d.(2) 6 5; (base + 8, s.key, Text "a"); (base + 6, s.key, Text "a"); link s.d.(2) 8 7 ] ();
        step ~undefine:[ "k" ] () ]);
  (* the last rule of equality gone in the group that defines a count *)
  let counted s = { name = "count"; vars = 2; where = [ q x s.l.(2) y ]; ranges = []; head = Give (q x (aggregate `Count s.count) (Val (Int 0))) } in
  let joined s = step ~define:[ functional "f" s.out ] ~plus:[ link s.l.(2) 4 7; link s.out 8 8; link s.out 8 0; link s.out 0 4 ] () in
  run "the last rule of equality removed, a count defined, one group" (fun s -> [ joined s; step ~undefine:[ "f" ] ~define:[ counted s ] () ]);
  run "the same, two groups" (fun s -> [ joined s; step ~undefine:[ "f" ] (); step ~define:[ counted s ] () ]);
  (* rules read on a relation with no fact, or on the facts of a thing that is another's now *)
  run "a class of two things, then a rule through a member's links" (fun s ->
      [ step ~define:[ under "s" s.l.(0) Schema.p_same; { name = "v"; vars = 4; where = [ q x s.via y; q z (prop_var 1) (Var 3) ]; ranges = []; head = Give (q z s.d.(1) x) } ]
          ~plus:[ (base + 8, s.via, Link s.l.(1)); (base + 5, s.via, Link s.l.(2)) ] ();
        step ~plus:[ link s.l.(0) 8 5 ] (); step ~plus:[ link s.l.(1) 0 7 ] () ]);
  (* a rule unfolded on a relation of one fact, in the group that takes its thing's class away, then used after it *)
  let short s = { name = "short"; vars = 3; where = [ q x s.d.(4) y; q y s.l.(0) z ]; ranges = []; head = Give (q x s.d.(1) y) } in
  run "a class gone with its rule and a fact of its thing told, one group, then a retraction" (fun s ->
      [ step ~define:[ short s; under "s" s.d.(1) Schema.p_same ] ~plus:[ link s.d.(4) 1 8; link s.d.(1) 4 8 ] ();
        step ~undefine:[ "s" ] ~plus:[ link s.l.(0) 8 7 ] (); step ~minus:[ link s.d.(4) 1 8 ] () ]);
  (* a rule that names a thing of a class of several *)
  let s, db, _, _ = history "a class" (fun s -> [ step ~define:[ functional "f" s.l.(2) ] ~plus:[ link s.l.(2) 3 2; link s.l.(2) 3 1 ] () ]) in
  let naming t = { name = "n"; vars = 2; where = [ q x s.out y ]; ranges = []; head = Give (q y s.d.(1) (Thing (base + t))) } in
  let refused t = match define db [ naming t ] with Error (Invalid m) -> String.ends_with ~suffix:"a thing the rules name keeps its own identity" m | _ -> false in
  C.check (refused 1 && refused 2) "a rule that names a thing the same as another is refused where it is defined";
  C.check (Result.is_ok (define db [ naming 3 ])) "a rule that names a thing of no class is taken";
  let s, db, _, _ = history "a rule that names a thing, over an empty relation" (fun s ->
      [ step ~define:[ under "s" s.l.(3) Schema.p_same; { name = "n"; vars = 2; where = [ q x s.l.(0) y; q y s.d.(3) (Thing (base + 3)) ]; ranges = []; head = Give (q x s.d.(3) y) } ] ~plus:[ link s.l.(0) 5 0 ] () ]) in
  C.check (Result.is_error (write db (adds [ link s.l.(3) 0 3 ]))) "a thing a rule names over an empty relation keeps its own identity";
  (* views *)
  let s, db, _, _ = history "one value, told and given by a rule" (fun s ->
      [ step ~define:[ { name = "o"; vars = 2; where = [ q x s.l.(0) y ]; ranges = []; head = Give (q x s.one.(0) y) } ] ~plus:[ link s.l.(0) 1 2; link s.one.(0) 1 2 ] () ]) in
  C.check (Result.is_error (write db (adds [ link s.one.(0) 1 3 ]))) "another value written while a rule still gives the first is refused";
  let hidden what steps h =
    let s, db, rules, told = history what steps in
    let left = S.filter (fun f -> not (says_hidden ~out:(-1) h f)) told and rules = List.filter (fun x -> not (names_hidden ~out:(-1) h x)) rules in
    match without (view db) h with
    | Error e -> C.fail "%s: the view is refused: %s" what (message e)
    | Ok w -> C.check (diff ~one:(fun p -> Array.mem p s.one) ~view:true w (List.filter (fun (r : rule) -> r.head <> Never) rules) left n = []) "%s: the view is not the model of what is left" what
  in
  hidden "a view without the thing a rule gives, beside a transitive property" (fun s ->
      [ step ~define:[ transitive "t" s.d.(0); { name = "all"; vars = 2; where = [ q x s.label y ]; ranges = []; head = Give (q x s.d.(0) (Thing (base + 1))) } ] ~plus:[ link s.d.(0) 4 1 ] () ])
    [ base + 1 ];
  hidden "a view without the thing two others are equal by" (fun s -> [ step ~define:[ functional "f" s.l.(0) ] ~plus:(four s) () ]) [ base + 7 ];
  let depot s = { name = "depot"; vars = 3; where = [ q x s.l.(0) y; q x (absent 0 s.l.(1)) z ]; ranges = []; head = Give (q x s.one.(0) (Thing (base + 8))) } in
  hidden "a view where a rule would give a second value" (fun s -> [ step ~define:[ depot s ] ~plus:[ link s.l.(0) 2 3; link s.l.(1) 2 1; link s.one.(0) 2 4 ] () ]) [ base + 1 ];
  hidden "a view where two rules give two values" (fun s ->
      [ step ~define:[ depot s; { (depot s) with name = "other"; head = Give (q x s.one.(0) y) } ] ~plus:[ link s.l.(0) 2 3; link s.l.(1) 2 1 ] () ])
    [ base + 1 ]

let () =
  let arg i = int_of_string Sys.argv.(i) in
  let first, last = match Array.length Sys.argv with 1 -> 1, 200 | 2 -> 1, arg 1 | _ -> arg 1, arg 2 in
  by_name ();
  for seed = first to last do
    try any_order seed; one_seed seed with e -> C.fail "seed %d raised %s" seed (Printexc.to_string e)
  done;
  Printf.printf "- model: seeds %d to %d: %s\n" first last
    (String.concat ", " (List.map (fun (k, n) -> Printf.sprintf "%d %s" n k) (List.sort compare (Hashtbl.fold (fun k n l -> (k, n) :: l) tally []))));
  C.finish "model"
