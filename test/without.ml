(* A view without some things says nothing that the database does not: over random ontologies, data and things left out,
   every fact of the view (Cepheus.without) holds in the database, for rules without Not and aggregates (fewer facts,
   fewer conclusions: only an axiom read in part would say more). The ontologies are written two ways: Turtle, loaded
   with the mapping's rules (blank nodes, lists, triples as loaded), and facts of the owl/ vocabulary, some of their
   parts given by rules; they are reasoned on by the EL reasoner or by OWL 2 RL.

     without.exe [SEEDS]     WITHOUT_SEED=N: that seed alone *)

open Cepheus
module C = Check
let _ = Cepheus_dl.El_view.vocab (* a value used: the program carries the reasoner *)

let ok = function Ok x -> x | Error e -> failwith (message e)
let section s = Printf.printf "- %s\n%!" s

(* what holds in the database: a fact, as its things' representatives; or, for the reasoner's, what follows from an
   unsatisfiable class or an inconsistent ontology, which it gives as one fact *)
let holds (v : view) (o : Owl.t) dl =
  let has e p t = Store.state v (Query.rep v e) p (Query.rep v t) > 0 in
  let bottom c = match dl with Some (d : Dl.t) -> has c d.equivalent_class o.nothing | None -> false in
  let inconsistent = bottom o.thing in
  fun e p (x : value) ->
    match dl, x with
    | _, Link t when p = Schema.p_same -> Query.rep v e = Query.rep v t (* a representative is not written the same as itself *)
    | Some d, Link t when p = d.sub_class_of || p = d.equivalent_class || p = d.type_ -> inconsistent || has e p t || bottom e
    | _, Link t -> has e p t
    | _, x -> (match Store.word v x with Some w -> Store.state v (Query.rep v e) p w > 0 | None -> false)

(* the view against a database of only what is left in it, its rules and its told facts: once every rule is taken away
   (and the reasoner's), no derived fact is left; once they are defined again over the told facts, the same facts, each
   told or derived as before. And every derived fact of the view has a proof (the first [proofs] of them) *)
let alone what ?(proofs = max_int) (w : view) =
  let states v =
    let l = ref [] in
    for e = 0 to Store.max_thing v do
      Store.iter_facts v e (fun p x -> if not (p = Schema.p_rule || p = Schema.p_name) then l := (e, p, x, Store.state v e p x) :: !l)
    done;
    List.sort compare !l
  in
  let held = states w in
  let show l = String.concat " " (List.filteri (fun i _ -> i < 6) (List.map (fun (e, p, x, s) -> Printf.sprintf "[%d %s %d]%d" e (match Schema.find w.schema p with Some d -> d.name | None -> string_of_int p) x s) l)) in
  let n = ref 0 in
  List.iter
    (fun (e, p, x, s) ->
      if s = 2 && !n < proofs then begin
        incr n;
        match Schema.find w.schema p with
        | None -> ()
        | Some d -> (
          (* cepheus/same as it is held: why reads its thing as its representative *)
          match if p = Schema.p_same then Reason.why w e p x else why w e p (Store.value w d.typ x) with
          | Some (By _) -> ()
          | _ | (exception _) -> C.fail "%s: no proof of %s" what (show [ (e, p, x, s) ]))
      end)
    held;
  let rules = C.rules_of w in
  if rules <> [] then begin
    let f = fork w in
    ignore (ok (undefine f (List.map (fun (r : rule) -> r.name) rules)));
    let left = List.filter (fun (_, _, _, s) -> s = 2) (states (view f)) in
    C.check (left = []) "%s: without its rules, derived facts stay: %s" what (show left);
    match define f rules with
    | Error e -> C.fail "%s: its rules over what is left: %s" what (message e)
    | Ok _ ->
      let anew = states (view f) in
      (* which thing of a class stands for it depends on the way there: then each is compared with the meaning *)
      let meant v =
        let ptyp p = Option.map (fun (d : prop) -> d.typ) (describe v p) in
        snd (C.eq_diff ~ptyp v) = []
      in
      let classes = List.filter (fun (_, p, _, _) -> p = Schema.p_same) in
      if anew <> held && not (classes anew <> classes held && meant w && meant (view f)) then
        C.fail "%s: not the database of what is left\n  more: %s\n  less: %s" what (show (List.filter (fun x -> not (List.mem x anew)) held)) (show (List.filter (fun x -> not (List.mem x held)) anew))
      else incr C.checks
  end

let seen = ref 0 and lost = ref 0 and views = ref 0

let compare_views what db (o : Owl.t) dl things =
  let v = view db in
  let show l = String.concat " " (List.map string_of_int l) in
  match without v things with
  | Error e -> C.fail "%s without %s: refused: %s" what (show things) (message e)
  | Ok w ->
    incr views;
    let holds = holds v o dl in
    let direct p = match dl with Some d -> p = d.direct_sub_class_of || p = d.direct_type | None -> false in
    let bad = ref [] and named = ref false in
    let count v = Store.facts v in
    seen := !seen + count w;
    lost := !lost + count v - count w;
    for e = Schema.first_thing to Store.max_thing w do
      Store.iter_facts w e (fun p x ->
          match Schema.find w.schema p with
          | None -> ()
          | Some d ->
            let x = Store.value w d.typ x in
            if List.mem e things || (match x with Link t -> List.mem t things | _ -> false) then named := true;
            (* the direct ones say what is between two classes in the view: they may be new *)
            if (not (direct p)) && not (holds e p x) then bad := Printf.sprintf "[%d %s %s]" e d.name (Value.to_string x) :: !bad)
    done;
    C.check (!bad = []) "%s without %s: the view says %s" what (show things) (String.concat " " !bad);
    C.check (not !named) "%s without %s: one of them is named" what (show things);
    alone (Printf.sprintf "%s without %s" what (show things)) ~proofs:12 w

(* the things left out: one, then some, of those given; and once any thing of the database, a blank node or a list's
   cell among them *)
let each r db o dl what named =
  let pick l = List.nth l (Rng.int r (List.length l)) in
  let v = view db in
  let any () = Schema.first_thing + Rng.int r (Store.max_thing v - Schema.first_thing + 1) in
  let builtin e = e = o.Owl.thing || e = o.nothing in
  List.iter
    (fun l -> match List.sort_uniq compare (List.filter (fun e -> not (builtin e)) l) with [] -> () | l -> compare_views what db o dl l)
    [ [ pick named ]; [ pick named ]; List.filter (fun _ -> Rng.int r 4 = 0) named; [ any () ]; [ any (); any () ] ]

(* ---- in Turtle ---- *)

let turtle r ~el =
  let b = Buffer.create 1024 in
  let c () = Printf.sprintf ":C%d" (Rng.int r 6) and i () = Printf.sprintf ":i%d" (Rng.int r 5) and p () = Printf.sprintf ":p%d" (Rng.int r 3) in
  let rec cls depth =
    if depth = 0 then c ()
    else
      let sub () = cls (Rng.int r depth) in
      let on s = Printf.sprintf "[ a owl:Restriction ; owl:onProperty %s ; %s ]" (p ()) s in
      let list f = "( " ^ String.concat " " (List.init (2 + Rng.int r 2) (fun _ -> f ())) ^ " )" in
      match Rng.int r 11 with
      | 0 | 1 -> Printf.sprintf "[ owl:intersectionOf %s ]" (list sub)
      | 2 -> Printf.sprintf "[ owl:unionOf %s ]" (list sub)
      | 3 -> Printf.sprintf "[ owl:oneOf %s ]" (list i)
      | 4 -> Printf.sprintf "[ owl:complementOf %s ]" (sub ())
      | 5 | 6 -> on ("owl:someValuesFrom " ^ sub ())
      | 7 -> on ("owl:allValuesFrom " ^ sub ())
      | 8 -> on ("owl:hasValue " ^ i ())
      | 9 -> on (if Rng.bool r then Printf.sprintf "owl:maxQualifiedCardinality \"1\"^^xsd:nonNegativeInteger ; owl:onClass %s" (c ())
                 else Printf.sprintf "owl:qualifiedCardinality \"2\"^^xsd:nonNegativeInteger ; owl:onClass %s" (c ()))
      | _ -> if Rng.bool r then on "owl:hasSelf true" else on "owl:maxCardinality \"1\"^^xsd:nonNegativeInteger"
  in
  let add fmt = Printf.ksprintf (fun s -> Buffer.add_string b s; Buffer.add_string b " .\n") fmt in
  Buffer.add_string b
    "@prefix : <https://example.org/w#> .\n@prefix owl: <http://www.w3.org/2002/07/owl#> .\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n";
  for k = 0 to 5 do add ":C%d a owl:Class" k done;
  for k = 0 to 2 do add ":p%d a owl:ObjectProperty" k done;
  for _ = 1 to 6 + Rng.int r 8 do
    match Rng.int r 16 with
    | 0 | 1 | 2 | 3 -> add "%s rdfs:subClassOf %s" (cls (Rng.int r 3)) (cls (Rng.int r 3))
    | 4 | 5 | 6 -> add "%s owl:equivalentClass %s" (c ()) (cls (1 + Rng.int r 2))
    | 7 -> add "%s owl:%s ( %s %s )" (c ()) (if Rng.bool r then "intersectionOf" else "unionOf") (cls (Rng.int r 2)) (c ())
    | 8 -> add "%s rdfs:%s %s" (p ()) (if Rng.bool r then "domain" else "range") (cls (Rng.int r 2))
    | 9 -> add "%s rdfs:subPropertyOf %s" (p ()) (p ())
    | 10 -> add "%s owl:propertyChainAxiom ( %s %s )" (p ()) (p ()) (p ())
    | 11 -> add "%s a owl:%s" (p ()) (List.nth [ "TransitiveProperty"; "ReflexiveProperty"; "SymmetricProperty"; "FunctionalProperty" ] (Rng.int r 4))
    | 12 -> add "%s owl:disjointUnionOf ( %s %s )" (c ()) (c ()) (c ())
    | 13 when not el -> add "%s owl:hasKey ( %s %s )" (c ()) (p ()) (p ())
    | 14 -> add "%s owl:inverseOf %s" (p ()) (p ())
    | _ -> add "%s a %s" (i ()) (cls (Rng.int r 2))
  done;
  for _ = 1 to 5 do add "%s a %s" (i ()) (c ()) done;
  for _ = 1 to 8 do add "%s %s %s" (i ()) (p ()) (i ()) done;
  Buffer.contents b

let refused = ref 0

let loaded ~el seed =
  let r = Rng.make seed in
  let db = fork empty in
  let doc = turtle r ~el in
  let dl = if el then Some (ok (Dl.setup db)) else None in
  let vo = ok (Cepheus_rdf.setup db) in
  let what = Printf.sprintf "seed %d (Turtle, %s)" seed (if el then "EL" else "RL") in
  match Cepheus_rdf.load_string db vo (Cepheus_rdf.options Cepheus_rdf.Turtle) doc with
  | Error (e, _) -> C.fail "%s: %s" what (Cepheus_rdf.load_error_message e)
  | Ok _ -> (
    ignore (ok (Cepheus_rdf.map_owl db vo));
    let rules = Cepheus_rdf.rules (view db) vo @ match dl with Some d -> [ Dl.el d ] | None -> Owl.rl vo.o in
    match define db rules with
    | Error e when el -> C.fail "%s: %s" what (message e)
    | Error _ -> incr refused (* a contradiction, which OWL 2 RL refuses *)
    | Ok _ ->
      let v = view db in
      let names = List.concat_map (fun (k, n) -> List.filter_map (fun i -> Cepheus_rdf.thing v vo (Printf.sprintf "https://example.org/w#%s%d" k i)) (List.init n Fun.id)) [ "C", 6; "i", 5; "p", 3 ] in
      each r db vo.o dl what names)

(* ---- in facts ---- *)

let written ~el seed =
  let r = Rng.make (100_000 + seed) in
  let db = fork empty in
  let dl = if el then Some (ok (Dl.setup db)) else None in
  let o = ok (Owl.setup db) in
  let[@warning "-8"] [ label; p0; p1; part; member; filler ] =
    ok (declare db [ prop "t/label" Ttext; prop ~many:true "t/p0" Tlink; prop ~many:true "t/p1" Tlink; prop ~many:true "t/part" Tlink;
                     prop ~many:true "t/member" Tlink; prop ~many:true "t/filler" Tlink ]) in
  let gives name body head = { name; vars = 2; where = [ { e = Var 0; p = body; v = Var 1 } ]; ranges = []; head = Give { e = Var 0; p = head; v = Var 1 } } in
  let rules =
    [ gives "part" part o.union_of; gives "filler" filler o.some_values_from ]
    @ match dl with Some d -> [ gives "member" member o.intersection_of; Dl.el d ] | None -> Owl.rl o
  in
  let what = Printf.sprintf "seed %d (facts, %s)" seed (if el then "EL" else "RL") in
  match define db rules with
  | Error e -> C.fail "%s: %s" what (message e)
  | Ok _ ->
    (* -1 .. -6: classes with a name; -7 .. -12: expressions, two of them named; -13 .. -17: individuals *)
    let c () = -1 - Rng.int r 6 and any () = -1 - Rng.int r 12 and i () = -13 - Rng.int r 5 and p () = if Rng.bool r then p0 else p1 in
    let expression x =
      match Rng.int r 6 with
      | 0 | 1 ->
        let members = if el && Rng.bool r then member else o.intersection_of in
        List.init (2 + Rng.int r 2) (fun k -> Resolve.Add (x, (if k = 0 then o.intersection_of else members), Link (any ())))
      | 2 -> List.init (2 + Rng.int r 2) (fun _ -> Resolve.Add (x, (if Rng.bool r then part else o.union_of), Link (any ())))
      | 3 -> List.init 2 (fun _ -> Resolve.Add (x, o.one_of, Link (i ())))
      | 4 -> [ Add (x, o.on_property, Link (p ())); Add (x, (if Rng.bool r then filler else o.some_values_from), Link (any ())) ]
      | _ -> [ Add (x, o.on_property, Link (p ())); Add (x, o.max_qualified_cardinality, Int 1); Add (x, o.on_class, Link (c ())) ]
    in
    let named x = Resolve.Add (x, label, Text (string_of_int x)) in
    let ops =
      List.init 6 (fun k -> named (-1 - k)) @ [ named (-11); named (-12) ] @ List.init 5 (fun k -> named (-13 - k))
      @ List.concat_map (fun k -> expression (-7 - k)) (List.init 6 Fun.id)
      @ List.init 8 (fun _ -> Resolve.Add (any (), (match Rng.int r 5 with 0 -> o.equivalent_class | _ -> o.sub_class_of), Link (any ())))
      @ List.init 8 (fun _ -> Resolve.Add (i (), o.type_, Link (any ())))
      @ List.init 8 (fun _ -> Resolve.Add (i (), p (), Link (i ())))
      @ if el then [] else [ Add (c (), o.has_key, Link p0); Add (c (), o.has_key, Link p1) ]
    in
    match write db ops with
    | Error e when el -> C.fail "%s: %s" what (message e)
    | Error _ -> incr refused
    | Ok rc -> each r db o dl what (List.filter_map (fun k -> List.assoc_opt (-1 - k) rc.things) (List.init 17 Fun.id))

(* ---- programs of several strata, some of whose rules name things ---- *)

(* the rules of a view that name none of [things] (their numbers under a property of [outside] are others') *)
let rules_left (v : view) things outside =
  List.filter
    (fun (r : rule) ->
      let term = function Thing e | Val (Link e) -> List.mem e things | _ -> false in
      let pat (q : pattern) =
        let p = if Rules.is_absent q.p then snd (Rules.absent_of q.p) else q.p in
        term q.e || (term q.v && not (List.mem p outside))
      in
      not (List.exists pat r.where || match r.head with Give h -> pat h | Never -> false))
    (C.rules_of v)

let programs seed =
  let r = Rng.make (200_000 + seed) in
  let db = fork empty in
  let pick a = a.(Rng.int r (Array.length a)) in
  let ps = Array.of_list (ok (declare db (prop ~many:true "p/title" Ttext :: List.init 8 (fun k -> prop ~many:true (Printf.sprintf "p/l%d" k) Tlink) @ [ prop "p/count" Tint; prop ~many:true "p/by" Tlink ]))) in
  let title = ps.(0) and count = ps.(9) and by = ps.(10) in
  ignore (ok (write db [ Add (by, Schema.p_outside, Bool true) ]));
  (* level k reads the levels below it and itself, its Nots the levels below: 1 and 2 are told *)
  let level k = ps.(1 + k) in
  let rc = ok (write db (List.init 8 (fun k -> Add (-(k + 1), title, Text (Printf.sprintf "t%d" (k mod 5)))))) in
  let things = Array.init 8 (fun k -> thing rc (-(k + 1))) in
  let rule k =
    let named () = Rng.int r 4 = 0 in
    let v n = if named () then Thing (pick things) else Var n in
    let first = { e = Var 0; p = level (Rng.int r k); v = Var 1 } in
    let second = match Rng.int r 5 with
      | 0 -> [ { e = Var 0; p = title; v = Val (Text (Printf.sprintf "t%d" (Rng.int r 5))) } ]
      | 1 -> [ { e = Var 0; p = by; v = v 1 } ]
      | 2 -> [ { e = v 1; p = level (Rng.int r (k + 1)); v = v 0 } ]
      | _ -> []
    in
    let nots = if Rng.int r 2 = 0 then [ { e = v 0; p = Rules.absent 0 (if Rng.int r 5 = 0 then by else level (Rng.int r k)); v = v 1 } ] else [] in
    { name = Printf.sprintf "r%d-%d" k (Rng.int r 3); vars = 2; where = (first :: second) @ nots; ranges = [];
      head = Give { e = v 0; p = level k; v = v 1 } }
  in
  let rules = List.concat (List.init 6 (fun i -> List.init (1 + Rng.int r 2) (fun _ -> rule (2 + i)))) in
  let rules = List.sort_uniq (fun (a : rule) (b : rule) -> compare a.name b.name) rules in
  let counts = { name = "count"; vars = 2; where = [ { e = Var 0; p = level (2 + Rng.int r 6); v = Var 1 } ]; ranges = [];
                 head = Give { e = Var 0; p = Rules.aggregate `Count count; v = Val (Int 0) } } in
  let told () = List.init 24 (fun _ -> Resolve.Add (pick things, (if Rng.int r 5 = 0 then by else level (Rng.int r (if Rng.int r 4 = 0 then 8 else 2))), Link (pick things))) in
  let what = Printf.sprintf "seed %d (program)" seed in
  ignore (ok (write db (told ())));
  match define db (counts :: rules) with
  | Error e -> C.fail "%s: %s" what (message e)
  | Ok _ ->
    ignore (ok (write db (told ())));
    let v = view db in
    List.iter
      (fun outside ->
        let things = List.sort_uniq compare (List.init (1 + Rng.int r 3) (fun _ -> pick things)) in
        let what = Printf.sprintf "%s without %s%s" what (String.concat " " (List.map string_of_int things)) (if outside = [] then "" else " (outside)") in
        match without ~outside v things with
        | Error e -> C.fail "%s: refused: %s" what (message e)
        | Ok w ->
          incr views;
          (* against the model: the told facts that name none of them, under the rules that name none of them *)
          let told = C.F.filter (fun (e, p, x) -> not (List.mem e things || (match x with Value.Link t -> List.mem t things && not (List.mem p outside) | _ -> false))) (C.asserted_facts v) in
          let left = rules_left v things outside in
          let by_name l = List.sort compare (List.map (fun (r : rule) -> r.name) l) in
          C.check (by_name (C.rules_of w) = by_name left) "%s: its rules: %s, not %s" what (String.concat " " (by_name (C.rules_of w))) (String.concat " " (by_name left));
          let want = C.perfect left told and got = C.user_facts w in
          C.check (C.F.equal got want) "%s: %s" what (C.show_diff got want);
          alone what w)
      [ []; []; [ by ] ]

let () =
  let seeds = try int_of_string Sys.argv.(1) with _ -> 400 in
  let first, last = match Sys.getenv_opt "WITHOUT_SEED" with Some k -> int_of_string k, int_of_string k | None -> 1, seeds in
  let run what f = section (Printf.sprintf "without: %s, seeds %d to %d: nothing the database does not say" what first last); for k = first to last do f k done in
  run "Turtle, the mapping and the EL reasoner" (loaded ~el:true);
  run "Turtle, the mapping and OWL 2 RL" (loaded ~el:false);
  run "facts, parts given by rules, the EL reasoner" (written ~el:true);
  run "facts, parts given by rules, OWL 2 RL" (written ~el:false);
  section (Printf.sprintf "without: programs of several strata, seeds %d to %d: the model of what is left, each fact with its proof" first last);
  for k = first to last do programs k done;
  Printf.printf "  %d views, %d facts in them, %d gone; %d ontologies refused by a contradiction\n%!" !views !seen !lost !refused;
  C.check (!views > 0 && !seen > 0 && !lost > 0) "the views hold facts, and lost some";
  C.finish "without"
