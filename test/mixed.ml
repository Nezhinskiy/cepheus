(* An ontology loaded from Turtle, reasoned on by dl/el or by OWL 2 RL's rules, with the RDF mapping's rules, equality, and
   properties that name nothing (Unnamed), under random groups: any told fact retracted, given back or copied onto another
   thing, rules undefined and defined. After each group, in views without some things and in views of those views, the
   facts are those of the same told facts with every rule taken away and defined again; and a view of a view says nothing
   that the view without both does not. A failure prints its seed: mixed.exe SEED SEED replays it. *)
open Cepheus
module C = Check

let () = Cepheus_dl.El_view.install ()
let ok = function Ok x -> x | Error e -> failwith (message e)
let failures = ref 0
let fail fmt = Printf.ksprintf (fun s -> incr failures; C.fail "%s" (if String.length s > 1000 then String.sub s 0 1000 else s)) fmt
let tally = Hashtbl.create 16
let count k = Hashtbl.replace tally k (1 + Option.value (Hashtbl.find_opt tally k) ~default:0)
(* a refusal's text, its numbers left out: one line of the tally each *)
let digits s = String.map (fun c -> if c >= '0' && c <= '9' then '#' else c) s
let cut s = digits (String.sub s 0 (min 70 (String.length s)))
(* a small ontology and its data, in Turtle; [el]: for the EL reasoner (no key) *)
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

let rules_of (v : view) = List.filter_map (fun (_, (nm, t)) -> Result.to_option (Rules.of_text nm t)) (Schema.rules v.schema)
(* a view's facts, each thing read as the smallest of its class; each thing's class; the facts only derived, counted *)
let states (v : view) =
  let h = Hashtbl.create 64 in
  let least x =
    if x < Schema.first_thing then x
    else
      match Hashtbl.find_opt h x with
      | Some y -> y
      | None -> let y = List.fold_left min x (Cepheus.same v x) in Hashtbl.replace h x y; y
  in
  let l = ref [] and c = ref [] and raw = ref 0 in
  for e = Schema.first_thing to Store.max_thing v do
    c := least e :: !c;
    Store.iter_facts v e (fun p w ->
        if p <> Schema.p_rule && p <> Schema.p_name then begin
          let d = Option.get (Schema.find v.schema p) in
          if Store.state v e p w = 2 then incr raw;
          if p <> Schema.p_same then l := (least e, d.name, match Store.value v d.typ w with Link t -> Link (least t) | x -> x) :: !l
        end)
  done;
  List.sort_uniq compare !l, !c, !raw
let show l =
  let one (e, p, x) = Printf.sprintf "[%d %s %s]" (e - 65536) p (match x with Link t when t >= 65536 -> string_of_int (t - 65536) | x -> Value.to_string x) in
  String.concat " " (List.map one (List.filteri (fun i _ -> i < 8) l))

(* the view's facts are those of what is told: every rule taken away leaves no derived fact, and all of them defined again
   give the same *)
let anew what (v : view) =
  let rs = rules_of v in
  if rs <> [] then begin
    let f = fork v in
    match write f (C.undefine_ops v (List.map (fun (r : rule) -> r.name) rs)) with
    | Error e -> fail "%s: undefine all: %s" what (message e)
    | Ok _ ->
      let _, _, raw = states (view f) in
      if raw > 0 then fail "%s: %d derived facts without a rule" what raw;
      match define f rs with
      | Error e -> count ("anew refused " ^ cut (message e))
      | Ok _ ->
        count "compared";
        incr C.checks;
        let (a, ca, _) = states v and (b, cb, _) = states (view f) in
        if ca <> cb then fail "%s: other classes" what;
        if a <> b then fail "%s: more %s | less %s" what (show (List.filter (fun x -> not (List.mem x b)) a)) (show (List.filter (fun x -> not (List.mem x a)) b))
  end
let one seed =
  let r = Rng.make seed in
  let el = Rng.int r 4 <> 0 in
  let db = fork empty in
  let dl = if el then Some (ok (Dl.setup db)) else None in
  let vo = ok (Cepheus_rdf.setup db) in
  let[@warning "-8"] [ note; mark ] = ok (declare db [ prop ~many:true "n/note" Ttext; prop ~many:true "n/mark" Tlink ]) in
  match Cepheus_rdf.load_string db vo (Cepheus_rdf.options Cepheus_rdf.Turtle) (turtle r ~el) with
  | Error _ -> count "load refused"
  | Ok _ ->
    ignore (ok (Cepheus_rdf.map_owl db vo));
    let o = vo.o in
    let x = Var 0 and y = Var 1 in
    let q e p v = { e; p; v } in
    let mine = [ { name = "mark"; vars = 2; where = [ q x o.type_ y ]; ranges = []; head = Give (q x mark y) };
                 { name = "note"; vars = 3; where = [ q x note y; q (Var 2) note y ]; ranges = []; head = Give (q x Schema.p_same (Var 2)) } ] in
    let equal (x : rule) = List.mem x.name [ "owl/eq"; "owl/prp-fp"; "owl/prp-ifp"; "owl/prp-key" ] in
    let all = Cepheus_rdf.rules (view db) vo @ (match dl with Some d -> Dl.el d :: (if Rng.bool r then List.filter equal (Owl.rl o) else []) | None -> Owl.rl o) @ mine in
    let start = List.filter (fun (x : rule) -> (x.name <> "note" && x.name <> "mark") || Rng.bool r) all in
    match define db start with
    | Error e -> count ("define refused " ^ cut (message e))
    | Ok _ ->
      let what g = Printf.sprintf "seed %d %s group %d" seed (if el then "EL" else "RL") g in
      let b0 = !failures in
      anew (what 0) (view db);
      let w3c = String.starts_with ~prefix:"http://www.w3.org" in
      let told v =
        let l = ref [] in
        for e = Schema.first_thing to Store.max_thing v do
          Store.iter_facts v e (fun p w ->
              if p <> Schema.p_rule && p <> Schema.p_name && Store.state v e p w = 1 then
                match Store.value v (Option.get (Schema.find v.schema p)).typ w with
                | Text s when w3c s -> ()
                | x -> l := (e, p, x) :: !l)
        done;
        Array.of_list !l
      in
      (* a thing of the OWL, RDF or RDFS vocabulary, or the same as one *)
      let vocabulary v w =
        let one w =
          let r = ref false in
          Store.iter_facts v w (fun p x ->
              let d = Option.get (Schema.find v.schema p) in
              if d.name = "rdf/iri" then match Store.value v d.typ x with Text s when w3c s -> r := true | _ -> ());
          !r
        in
        List.exists one (Cepheus.same v w)
      in
      let gone = ref [] in
      for g = 1 to 4 do if !failures = b0 then begin
        let v = view db in
        let t = told v in
        let mx = Store.max_thing v in
        let any () = 65536 + Rng.int r (mx - 65535) in
        let seen = ref [] in
        let fresh f mk = if List.mem f !seen then None else (seen := f :: !seen; Some (mk f)) in
        let op _ =
          let add (e, p, x) = Add (e, p, x) in
          Option.to_list
            (match Rng.int r 8 with
             | 0 | 1 | 2 | 3 -> fresh t.(Rng.int r (Array.length t)) (fun (e, p, x) -> gone := (e, p, x) :: !gone; Retract (e, p, x))
             | 4 when !gone <> [] -> fresh (List.nth !gone (Rng.int r (List.length !gone))) add
             | 5 -> let w = any () in if vocabulary v w then None else fresh (w, note, Text (Printf.sprintf "n%d" (Rng.int r 4))) add
             | _ -> let _, p, x = t.(Rng.int r (Array.length t)) in fresh (any (), p, x) add)
        in
        let ops = List.concat (List.init (1 + Rng.int r 3) op) in
        let cur = rules_of v in
        let und = if Rng.int r 3 = 0 then List.filter (fun _ -> Rng.int r (max 2 (List.length cur / 2)) = 0) cur else [] in
        let there (x : rule) = List.exists (fun (y : rule) -> y.name = x.name) cur in
        let def = if Rng.int r 3 = 0 then List.filter (fun x -> (not (there x)) && Rng.bool r) all else [] in
        let un =
          if Rng.int r 3 <> 0 then []
          else match Resolve.unnamed v ~on:(Rng.bool r) [ (if Rng.bool r then note else mark) ] with Ok l -> l | Error m -> failwith m
        in
        match define_ops v def with
        | Error e -> count ("define_ops " ^ cut (message e))
        | Ok (d, _) ->
          match write db (C.undefine_ops v (List.map (fun (x : rule) -> x.name) und) @ d @ un @ ops) with
          | Error e -> count ("refused " ^ cut (message e))
          | Ok _ -> count "groups"; if un <> [] then count "groups with Unnamed"; anew (what g) (view db)
      end done;
      if !failures = b0 then for _ = 1 to 2 do
        let mx = Store.max_thing (view db) in
        let some () =
          List.init (1 + Rng.int r 2) (fun _ -> 65536 + Rng.int r (mx - 65535))
          |> List.filter (fun e -> e <> o.thing && e <> o.nothing) |> List.sort_uniq compare
        in
        let h = some () and h2 = some () in
        let nm l = String.concat "," (List.map (fun x -> string_of_int (x - 65536)) l) in
        match without (view db) h with
        | Error e -> fail "%s VIEW %s refused %s" (what 9) (nm h) (message e)
        | Ok w -> count "views"; anew (Printf.sprintf "%s VIEW %s" (what 9) (nm h)) w;
          match without w h2, without (view db) (List.sort_uniq compare (h @ h2)) with
          | Ok w2, Ok both -> count "views of views"; anew (Printf.sprintf "%s VIEW %s OF VIEW %s" (what 9) (nm h2) (nm h)) w2;
            let (a, _, _) = states w2 and (b, _, _) = states both in
            let more = List.filter (fun f -> not (List.mem f b)) a in
            if more <> [] then fail "SAYS MORE %s %s then %s: %s" (what 9) (nm h) (nm h2) (show more)
          | r1, r2 ->
            let m = function Ok _ -> "ok" | Error e -> message e in
            fail "%s VIEW %s of view %s refused: view of view %s; both at once %s" (what 9) (nm h2) (nm h) (m r1) (m r2)
      done
(* the seeds on which a reasoner's facts were once wrong: a triple of an expression written alone (10295, 10645, 12181,
   12218, 13064), a view that kept what only the thing it lacks said (11827), a view refused for a cardinality as a
   type (14458, 14468); and an expression that contains itself, whose write never ended (102636) *)
let known = [ 10295; 10645; 11827; 12181; 12218; 13064; 14458; 14468; 102636 ]

let () =
  let first, last = match Sys.argv with [| _; a; b |] -> int_of_string a, int_of_string b | [| _; n |] -> 1, int_of_string n | _ -> 1, 60 in
  let run k = try one k with e -> fail "seed %d raised %s" k (Printexc.to_string e) in
  List.iter run known;
  for k = first to last do run k done;
  Printf.printf "- mixed: seeds %d to %d\n" first last;
  List.iter (fun (k, n) -> Printf.printf "  %6d %s\n" n k) (List.sort compare (Hashtbl.fold (fun k n l -> (k, n) :: l) tally []));
  C.finish "mixed"
