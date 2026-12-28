(* A view without some things: what is written of them taken away, so that a question sees the database as if nothing
   had been said of them (Suppose's without). What follows from those facts goes with them, by the rules: a derived
   fact stays if and only if a proof of it is left, where filtering one proof (Why) would hide a fact that another
   proof gives. This is the filtering of an ontology by its axioms' access rights, each entailment seen by who sees
   one of its justifications whole (Baader, Knechtel, Peñaloza, "Context-dependent views to axioms and consequences of
   Semantic Web ontologies", Journal of Web Semantics 12-13, 2012), here on facts and by retraction.

   Facts and axioms are not one to one, though. An axiom is a set of facts read together: an intersection's members,
   a restriction's property and class. Rules whose body names facts one by one are monotone (fewer facts, fewer
   conclusions), but a list read whole is not: without one member, "A and B" would read as "A", which says more. So
   an axiom goes whole:
   - an expression that loses a part, when it has no name of its own (an RDF blank node, a list's cell), is left out
     as if it had been given, with every axiom that names it;
   - a class with a name keeps its name and loses its whole definition ([expression]), or the whole of a list that a
     rule's template reads (Rules.every: a key's properties).
   A rule that names one of the things itself is left out too: its head would say something of the thing, and its body
   (a Not over it) would read an absence that only the view has. *)

type error =
  | Failed of Resolve.error
  | Too_many of int  (* more changes than the cap: a view past its room *)
  | Denied  (* a fact to take away is of a property the asker may not read *)

(* the things a view is made without, at most: looked at before anything else is done with them *)
let max_things = 1_000_000

let too_many_things n = Printf.sprintf "a view is made without %d things at most, not %d" max_things n
let denied = "the things to leave out have facts this token may not read: a token that reads them asks for this view"
let past cap = Printf.sprintf "a Suppose view holds %d changes at most: the things to leave out have more facts" cap

(* ---- what a property's facts are to their thing ---- *)

type role =
  | Plain  (* a fact that says one thing alone: read apart from the others *)
  | Expression  (* a part of the class expression its thing is or is defined by *)
  | Cell  (* another triple of OWL's RDF form (a list's cell, an axiom's node): a part of its thing when that is a blank node *)
  | Whole  (* a value of a list that a rule's template reads whole *)

let expressions =
  List.map (fun n -> "owl/" ^ n)
    [ "IntersectionOf"; "UnionOf"; "OneOf"; "ComplementOf"; "OnProperty"; "SomeValuesFrom"; "AllValuesFrom"; "HasValue";
      "MaxCardinality"; "MaxQualifiedCardinality"; "OnClass"; "HasSelf" ]

(* the same in OWL's RDF form, as a load keeps them (rdf/<IRI>, then the suffix of their object's kind) *)
let raw_expressions =
  [ "intersectionOf"; "unionOf"; "oneOf"; "complementOf"; "disjointUnionOf"; "onProperty"; "onProperties"; "someValuesFrom";
    "allValuesFrom"; "hasValue"; "hasSelf"; "cardinality"; "minCardinality"; "maxCardinality"; "qualifiedCardinality";
    "minQualifiedCardinality"; "maxQualifiedCardinality"; "onClass"; "onDataRange"; "onDatatype"; "withRestrictions";
    "datatypeComplementOf" ]

let role_of name =
  if List.mem name expressions then Expression
  else if String.starts_with ~prefix:"rdf/http" name && El_hook.loader_property name then begin
    let iri = List.hd (String.split_on_char ' ' (String.sub name 4 (String.length name - 4))) in
    match String.rindex_opt iri '#' with
    | Some i when List.mem (String.sub iri (i + 1) (String.length iri - i - 1)) raw_expressions -> Expression
    | _ -> Cell
  end
  else Plain

(* ---- the removal ---- *)

type t = {
  orig : Store.view;  (* the view before anything is taken away: what is a blank node is said there *)
  cap : int;
  may : int -> bool;
  outside : (int, unit) Hashtbl.t;
  hidden : (int, unit) Hashtbl.t;  (* the things left out, with the expressions that go with them *)
  stripped : (int * int, int) Hashtbl.t;  (* a named thing whose definition (0) or list (its property) is taken away: in which round *)
  roles : role array;
  names : bool array;  (* the properties whose facts, as told, name their thing *)
  iri : int;
  expressions : int list;  (* the properties of [Expression] *)
  raw : bool;  (* the database holds OWL's RDF form *)
  mutable round : int;
  mutable taken : int;
  mutable ops : Resolve.op list;  (* those to come, the newest first *)
  mutable frontier : int list;
  ask : unit -> unit;  (* called from time to time: it ends the work by raising (Reason.stop) *)
  mutable asked : int;
}

exception Stop of error

(* one more thing or fact looked at *)
let look t =
  t.asked <- t.asked + 1;
  if t.asked land 1023 = 0 then t.ask ()

let push t op =
  look t;
  t.taken <- t.taken + 1;
  if t.taken > t.cap then raise_notrace (Stop (Too_many t.cap));
  t.ops <- op :: t.ops

(* the retraction of an asserted fact, by its word *)
let take t (v : Store.view) (d : Schema.prop) e p w =
  if not (t.may p) then raise_notrace (Stop Denied);
  push t (Resolve.Retract (e, p, Store.value v d.typ w))

let hide t e =
  if e >= Schema.first_thing && not (Hashtbl.mem t.hidden e) then begin
    Hashtbl.replace t.hidden e ();
    t.frontier <- e :: t.frontier
  end

(* has a thing a fact that names it: one a program wrote, outside OWL's vocabulary, the RDF loader's own properties and
   those marked as naming nothing; what a rule gives says nothing of whether a thing is a node *)
let named t (v : Store.view) e =
  let r = ref false in
  Store.iter_facts v e (fun p w ->
      if (not !r) && t.names.(p) && (p <> t.iri || El_hook.iri_names v w) && Store.state v e p w = 1 then r := true);
  !r

(* the asserted values of thing [e]'s property [p] taken away *)
let strip t (v : Store.view) e p =
  match Schema.find v.schema p with
  | None -> ()
  | Some d -> Store.iter_values_st v e p (fun w st -> if st = 1 then take t v d e p w)

(* thing [e], not left out, loses a fact of [p]: what must go with it *)
let loses t (v : Store.view) e p =
  match t.roles.(p) with
  | Plain -> ()
  | (Expression | Cell) when not (named t t.orig e) -> hide t e
  | Cell -> ()
  | Expression ->
    (match Hashtbl.find_opt t.stripped (e, 0) with
     | None ->
       Hashtbl.replace t.stripped (e, 0) t.round;
       List.iter (strip t v e) t.expressions
     | Some r ->
       (* a part that rules give from other facts is left of a definition taken away in a round before: the thing goes *)
       if r < t.round && List.exists (fun q -> Store.has_value v e q) t.expressions then hide t e)
  | Whole ->
    if not (Hashtbl.mem t.stripped (e, p)) then begin
      Hashtbl.replace t.stripped (e, p) t.round;
      strip t v e p
    end

(* the facts of the things of the frontier in view [v], and the links to them, until no thing is added *)
let rec spread t (v : Store.view) =
  match t.frontier with
  | [] -> ()
  | things ->
    t.frontier <- [];
    let read p = (not (Schema.is_system p)) && (not (Schema.retired v.schema p)) && not (Schema.is_stamp v.schema p) in
    let own e =
      look t;
      let ps = ref [] in
      Store.iter_facts v e (fun p _ -> match !ps with q :: _ when q = p -> () | _ -> ps := p :: !ps);
      List.iter (fun p -> if read p then strip t v e p) (List.rev !ps)
    in
    List.iter own things;
    (* the links of property [p] to the things, from the others (the facts of a thing left out are taken with it): by
       the fewest reads, a lookup a thing or every fact of p *)
    let set = Hashtbl.create 64 and count = List.length things in
    List.iter (fun e -> Hashtbl.replace set e ()) things;
    for p = Schema.first_prop to Schema.count v.schema - 1 do
      match Schema.find v.schema p with
      | Some ({ typ = Value.Tlink; _ } as d) when read p && not (Hashtbl.mem t.outside p) ->
        let link e x =
          look t;
          if not (Hashtbl.mem t.hidden e) then begin
            let st = Store.state v e p x in
            if st = 1 then take t v d e p x;
            if st > 0 then loses t v e p
          end
        in
        let facts = Store.count_prop v p in
        t.ask ();
        if facts > 0 then
          if count <= facts then List.iter (fun x -> let l = ref [] in Store.iter_things v p x (fun e -> l := e :: !l); List.iter (fun e -> link e x) !l) things
          else begin
            let l = ref [] in
            Store.iter_prop v p (fun e x -> if Hashtbl.mem set x then l := (e, x) :: !l);
            List.iter (fun (e, x) -> link e x) !l
          end
      | _ -> ()
    done;
    spread t v

(* the rules of view [v] that name a thing left out, taken away; the value of a link of [outside] is a number of another
   database, and names none *)
let rules t (v : Store.view) =
  let out e = Hashtbl.mem t.hidden e in
  let term = function Query.Thing e | Val (Value.Link e) -> out e | _ -> false in
  let value = function Value.Link e -> out e | _ -> false in
  let other p =
    let p =
      if Rules.is_absent p then snd (Rules.absent_of p) else if Rules.is_every p then Rules.every_of p
      else if Rules.is_optional p then Rules.optional_of p else Rules.head_prop p
    in
    Hashtbl.mem t.outside p
  in
  let pat (q : Query.pattern) = term q.e || (term q.v && not (other q.p)) in
  List.iter
    (fun (id, (name, text)) ->
      match Rules.of_text name text with
      | Ok r when List.exists pat r.where || List.exists (fun (_, a, b) -> value a || value b) r.ranges
                  || (match r.head with Give h -> pat h | Never -> false) ->
        push t (Resolve.Retract (id, Schema.p_rule, Text text));
        push t (Resolve.Retract (id, Schema.p_name, Text name))
      | _ -> ())
    (Schema.rules v.schema)

let caught f = match f () with x -> Ok x | exception Stop e -> Error e

(* What a view of [v] without [things] takes away: the asserted facts of each and the links to it, and what goes with
   them (above). [outside]: links left as they are, their numbers being those of another database's things: each marked
   cepheus/outside. [may]: the properties the asker may read (all of them if not given). [ask]: called from time to time
   while the plan is made, and applied: it ends the work by raising. *)
let plan ?(ask = ignore) ?(cap = max_int) ?(outside = []) ?(may = fun _ -> true) (v : Store.view) things : (t, error) result =
  let invalid fmt = Printf.ksprintf (fun s -> Error (Failed (Invalid s))) fmt in
  let marked p = let r = ref false in Store.iter_values v p Schema.p_outside (fun w -> if w <> 0 then r := true); !r in
  if List.compare_length_with things max_things > 0 then invalid "%s" (too_many_things (List.length things))
  else
    match List.find_opt (fun e -> e < Schema.first_thing) things, List.find_opt (fun p -> Schema.find v.schema p = None || not (marked p)) outside with
    | Some e, _ -> invalid "#%d is no thing of a program: a view is made without things, not without properties or rules" e
    | None, Some p ->
      invalid "%s names things of this database only: outside is for the links declared with outside = true"
        (match Schema.find v.schema p with Some d -> d.name | None -> string_of_int p)
    | None, None ->
      let n = Schema.count v.schema in
      let name p = match Schema.find v.schema p with Some d -> d.name | None -> "" in
      let roles = Array.init n (fun p -> role_of (name p)) in
      List.iter
        (fun (_, (name, text)) ->
          match Rules.of_text name text with
          | Ok r -> List.iter (fun (q : Query.pattern) -> if Rules.is_every q.p && roles.(Rules.every_of q.p) = Plain then roles.(Rules.every_of q.p) <- Whole) r.where
          | Error _ -> ())
        (Schema.rules v.schema);
      let unnamed = El_hook.unnamed v in
      let names =
        Array.init n (fun p ->
            let s = name p in
            not (Schema.is_system p || List.mem p unnamed || String.starts_with ~prefix:"owl/" s || List.mem s El_hook.outputs || El_hook.loader_property s))
      in
      let t =
        { orig = v; cap; may; outside = Hashtbl.create 8; hidden = Hashtbl.create 64; stripped = Hashtbl.create 8; roles; names;
          iri = (match Schema.by_name v.schema "rdf/iri" with Some p -> p | None -> -1);
          expressions = List.filter (fun p -> roles.(p) = Expression) (List.init n Fun.id); raw = Array.mem Cell roles; round = 0; taken = 0; ops = [];
          frontier = []; ask; asked = 0 }
      in
      List.iter (fun p -> Hashtbl.replace t.outside p ()) outside;
      caught (fun () ->
          List.iter (hide t) things;
          spread t v;
          if things <> [] then rules t v;
          t)

(* the retractions of a plan, before [apply] *)
let ops t = List.rev t.ops

(* What the group [g], which made [v], took of the things that stay, by the rules too: what must go with it. A thing
   that lost its name only (a link to a thing left out) and keeps triples of OWL's RDF form would read as a blank
   node's expression: those go. *)
let after t (v : Store.view) (g : Group.t) =
  let seen = Hashtbl.create 64 in
  Array.iter
    (fun (c : Group.change) ->
      look t;
      if (c.kind = Retracted || c.kind = Underived) && c.e >= Schema.first_thing && c.p < Array.length t.roles && not (Hashtbl.mem t.hidden c.e) then begin
        if t.roles.(c.p) <> Plain then loses t v c.e c.p
        else if t.raw && t.names.(c.p) && not (Hashtbl.mem seen c.e) then begin
          Hashtbl.replace seen c.e ();
          if not (named t v c.e) then
            Store.iter_facts v c.e (fun p w ->
                if t.roles.(p) = Cell && Store.state v c.e p w = 1 then
                  match Schema.find v.schema p with Some d -> take t v d c.e p w | None -> ())
        end
      end)
    g.changes;
  spread t v

(* The view of a plan: its retractions, each round a group of its own, with what the rules make of them, until nothing
   more goes (one round, but where a rule gave a part of an axiom); with the number of its changes. No constraint
   refuses it and no link's onDelete follows it: nothing is deleted. *)
let apply t ~time : (Store.view * int, error) result =
  let rec go (v : Store.view) n =
    match ops t with
    | [] -> Ok (v, n)
    | l -> (
      t.ops <- [];
      t.round <- t.round + 1;
      match Resolve.resolve ~leaving:true ~stop:(Reason.asked t.ask) v ~n:(v.group + 1) ~time ~by:0 ~why:"suppose" l with
      | Error e -> Error (Failed e)
      | Ok (v', g, _) -> (
        let n = n + Array.length g.changes and left = Hashtbl.length t.hidden in
        if n > t.cap then Error (Too_many t.cap)
        else
          match caught (fun () -> after t v' g; if Hashtbl.length t.hidden > left then rules t v') with
          | Ok () -> go v' n
          | Error e -> Error e))
  in
  go { t.orig with part = max 1 t.orig.part } 0
