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
    C.check (not !named) "%s without %s: one of them is named" what (show things)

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

let () =
  let seeds = try int_of_string Sys.argv.(1) with _ -> 400 in
  let first, last = match Sys.getenv_opt "WITHOUT_SEED" with Some k -> int_of_string k, int_of_string k | None -> 1, seeds in
  let run what f = section (Printf.sprintf "without: %s, seeds %d to %d: nothing the database does not say" what first last); for k = first to last do f k done in
  run "Turtle, the mapping and the EL reasoner" (loaded ~el:true);
  run "Turtle, the mapping and OWL 2 RL" (loaded ~el:false);
  run "facts, parts given by rules, the EL reasoner" (written ~el:true);
  run "facts, parts given by rules, OWL 2 RL" (written ~el:false);
  Printf.printf "  %d views, %d facts in them, %d gone; %d ontologies refused by a contradiction\n%!" !views !seen !lost !refused;
  C.check (!views > 0 && !seen > 0 && !lost > 0) "the views hold facts, and lost some";
  C.finish "without"
