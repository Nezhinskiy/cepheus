(* The rules that give OWL's axioms of a loaded document, or of a program that writes them as a document's, to the
   library OWL 2 RL and to the EL reasoner: without the engine's writer, so that the Cesia package's engine defines
   them too (owl.Mapping).

   They read what the mapping stores (rdf_kinds.ml): a predicate's thing and its members, one a kind of object. *)

open Cepheus
open Rdf_kinds
module T = Rdf_term

(* ---- the rules that give the members what is written about their predicates ----
   m, m2: members; t, t2: predicates' things; k: a member's suffix (two members of one kind: the same suffix). A
   property of literals takes no range, no inverse, no symmetry or transitivity: their heads would put a literal where a
   thing goes, which refuses the group (so those go to the members of links, suffix ""). *)

(* the rules only a database with the EL reasoner's own inputs has (owl/Reflexive, owl/HasSelf: Cepheus.Dl.setup,
   dl.Inputs in Cesia) *)
let el_rules = [ "rdf/map-char-ReflexiveProperty"; "rdf/map-hasSelf"; "rdf/map-onProperty-hasSelf" ]

(** The mapping's rules for the database of these reads (a view's, or a server's over the wire), its vocabulary set
    up ([setup_at]); [el_rules] left out when their inputs are not declared. Raises [Failure] when the setup did not
    run. *)
let rules_in (reads : reads) (vo : vocab) : rule list =
  let o = vo.o in
  let var n = Var n in
  let t = var 0 and m = var 1 and k = var 2 and t2 = var 3 and m2 = var 4 and q = var 5 and c = var 6 and r = var 7 in
  let pat e p v : pattern = { e; p; v } in
  let link_only = pat m vo.kind (Val (Text "")) in
  (* a rule, its variables numbered densely in the order they appear *)
  let rule name _ where head =
    let map = Hashtbl.create 8 and n = ref 0 in
    let tm = function Var x -> Var (match Hashtbl.find_opt map x with Some j -> j | None -> let j = !n in Hashtbl.replace map x j; incr n; j) | x -> x in
    let pt (a : pattern) = let e = tm a.e in let v = tm a.v in { a with e; v } in
    let where = List.map pt where in
    let head = pt head in
    { name = "rdf/map-" ^ name; vars = !n; where; ranges = []; head = Give head }
  in
  let need what = function Some x -> x | None -> failwith ("Rdf_rules.rules: " ^ what ^ " is missing: run setup first") in
  let raw pred suffix = need pred (property_in reads vo ~pred ~suffix) in
  let cls name = need name (thing_in reads vo (T.owl ^ name)) in
  let tru = Val (Bool true) in
  let characteristic (cname, scope) field =
    rule ("char-" ^ cname) 3
      ([ pat t o.type_ (Thing (cls cname)); pat m vo.predicate t ] @ if scope = `Link then [ link_only ] else [])
      (pat m field tru)
  in
  let fields = [ o.functional; o.inverse_functional; o.transitive; o.symmetric; o.asymmetric; o.irreflexive ] in
  let per_kind name pred field ~links =
    rule name 6
      ([ pat t (raw pred "") t2; pat m vo.predicate t; pat m vo.kind k; pat m2 vo.predicate t2; pat m2 vo.kind k; pat m2 o.property q ]
       @ if links then [ link_only ] else [])
      (pat m field q)
  in
  let onp = raw (T.owl ^ "onProperty") "" in
  let on_property name extra ~links =
    rule ("onProperty-" ^ name) 8
      ([ pat r onp t; extra; pat m vo.predicate t; pat m o.property q ] @ if links then [ link_only ] else [])
      (pat r o.on_property q)
  in
  (* OWL 2 EL's own inputs, for the EL reasoner, when its vocabulary is declared ([el_rules]) *)
  let el =
    (* a database set up before these were part of the setup has neither: none of these rules then *)
    let raw_self = property_in reads vo ~pred:(fst has_self) ~suffix:(snd has_self) in
    match reads.property_named "owl/Reflexive", reads.property_named "owl/HasSelf", thing_in reads vo (T.owl ^ "ReflexiveProperty"), raw_self with
    | Some reflexive, Some self, Some _, Some raw_self ->
      [ characteristic ("ReflexiveProperty", `Link) reflexive;
        rule "hasSelf" 2 [ pat r raw_self tru ] (pat r self tru);
        on_property "hasSelf" (pat r raw_self tru) ~links:true ]
    | _ -> []
  in
  el
  @ List.map2 characteristic characteristic_classes fields
  @ [ rule "domain" 7 [ pat t o.domain c; pat m vo.predicate t ] (pat m o.domain c);
      rule "range" 7 [ pat t o.range c; pat m vo.predicate t; link_only ] (pat m o.range c);
      per_kind "subPropertyOf" (T.rdfs ^ "subPropertyOf") o.sub_property_of ~links:false;
      per_kind "equivalentProperty" (T.owl ^ "equivalentProperty") o.equivalent_property ~links:false;
      per_kind "propertyDisjointWith" (T.owl ^ "propertyDisjointWith") o.property_disjoint_with ~links:false;
      per_kind "inverseOf" (T.owl ^ "inverseOf") o.inverse_of ~links:true;
      rule "disjointPair" 2 [ pat t vo.disjoint_pair t2 ] (pat t o.disjoint_with t2);
      rule "differentPair" 2 [ pat t vo.different_pair t2 ] (pat t o.different_from t2);
      rule "disjointPropertyPair" 6
        [ pat t vo.pdw_pair t2; pat m vo.predicate t; pat m vo.kind k; pat m2 vo.predicate t2; pat m2 vo.kind k; pat m2 o.property q ]
        (pat m o.property_disjoint_with q);
      on_property "someValuesFrom" (pat r o.some_values_from c) ~links:false;
      on_property "maxCardinality" (pat r o.max_cardinality (var 2)) ~links:false;
      on_property "maxQualifiedCardinality" (pat r o.max_qualified_cardinality (var 2)) ~links:false;
      on_property "allValuesFrom" (pat r o.all_values_from c) ~links:true;
      on_property "hasValue" (pat r o.has_value c) ~links:true;
      rule "assertionProperty" 8 [ pat r (raw (T.owl ^ "assertionProperty") "") t; pat m vo.predicate t; pat m o.property q ] (pat r o.assertion_property q) ]
  @ List.concat_map
      (fun (pred, field) ->
        List.map
          (fun dt -> rule (pred ^ "-" ^ dt) 2 [ pat r (raw (T.owl ^ pred) (" ^^" ^ T.xsd ^ dt)) (var 2) ] (pat r field (var 2)))
          [ "nonNegativeInteger"; "integer" ])
      [ "maxCardinality", o.max_cardinality; "maxQualifiedCardinality", o.max_qualified_cardinality ]

(** The mapping's rules for a view. *)
let rules (v : view) (vo : vocab) : rule list = rules_in (reads_of v) vo
