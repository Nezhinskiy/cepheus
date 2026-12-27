(* A view without some things: what is written of them taken away, so that a question sees the database as if nothing
   had been said of them (Suppose's without). What follows from those facts goes with them, by the rules: a derived
   fact stays if and only if a proof of it is left, where filtering one proof (Why) would hide a fact that another
   proof gives. This is the filtering of an ontology by its axioms' access rights, each entailment seen by who sees
   one of its justifications whole (Baader, Knechtel, Peñaloza, "Context-dependent views to axioms and consequences of
   Semantic Web ontologies", Journal of Web Semantics 12-13, 2012), here on facts and by retraction. *)

type error = Failed of Resolve.error | Too_many of int  (* more facts than the cap: a view past its room *)

(* The retraction of every asserted fact of view [v] whose thing or whose link is one of [things], each once: the
   things' own facts (read by thing), then the links to them (read by value). A thing with no fact is no error; a
   number of the schema or of the database's own is Invalid. A fact only derived is left to the rules. A link of a
   property marked cepheus/outside counts as any: the mark says that it may name a thing of another database, not
   that it does. The facts of a retired property (a change of the schema) are read by nothing: they stay. *)
let ops ?(cap = max_int) (v : Store.view) things : (Resolve.op list, error) result =
  match List.find_opt (fun e -> e < Schema.first_thing) things with
  | Some e -> Error (Failed (Invalid (Printf.sprintf "#%d is no thing of a program: a view is made without things, not without properties or rules" e)))
  | None -> (
    let things = List.sort_uniq compare things in
    let set = Hashtbl.create 64 in
    List.iter (fun e -> Hashtbl.replace set e ()) things;
    let out = ref [] and n = ref 0 in
    let exception Past in
    let push e p x =
      incr n;
      if !n > cap then raise_notrace Past;
      out := Resolve.Retract (e, p, x) :: !out
    in
    let read p = (not (Schema.is_system p)) && (not (Schema.retired v.schema p)) && not (Schema.is_stamp v.schema p) in
    let own e =
      let ps = ref [] in
      Store.iter_facts v e (fun p _ -> match !ps with q :: _ when q = p -> () | _ -> ps := p :: !ps);
      List.iter
        (fun p ->
          match Schema.find v.schema p with
          | Some d when read p -> Store.iter_values_st v e p (fun w st -> if st = 1 then push e p (Store.value v d.typ w))
          | _ -> ())
        (List.rev !ps)
    in
    (* the links of property [p] to the things, from things not of the set (whose facts are taken already): by the
       fewest reads, a lookup a thing or every fact of p *)
    let count = List.length things in
    let links p =
      let link e t = if (not (Hashtbl.mem set e)) && Store.state v e p t = 1 then push e p (Value.Link t) in
      let facts = Store.count_prop v p in
      if facts > 0 then
        if count <= facts then List.iter (fun t -> Store.iter_things v p t (fun e -> link e t)) things
        else Store.iter_prop v p (fun e t -> if Hashtbl.mem set t then link e t)
    in
    match
      List.iter own things;
      if things <> [] then
        for p = Schema.first_prop to Schema.count v.schema - 1 do
          match Schema.find v.schema p with Some { typ = Value.Tlink; _ } when read p -> links p | _ -> ()
        done
    with
    | () -> Ok (List.rev !out)
    | exception Past -> Error (Too_many cap))

(* The view [v] without the things, a group of its own ([time], [n]: the group's), and its changes: those taken away
   and what the rules make of them *)
let apply (v : Store.view) ops ~time =
  if ops = [] then Ok (v, 0)
  else
    match Resolve.resolve v ~n:(v.group + 1) ~time ~by:0 ~why:"suppose" ops with
    | Ok (v', (g : Group.t), _) -> Ok (v', Array.length g.changes)
    | Error e -> Error e
