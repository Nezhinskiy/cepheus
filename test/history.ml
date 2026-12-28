(* The history: past views, groups read backwards, revert and restore.

   - at: on random workloads with rules (two defined at the start, one defined and one undefined along the way), on a
     disk database of small journal segments (merged now and then) and on a fork, every past group's view: its facts,
     asserted and derived, with their states, and its rules, are those of the view the database gave after that group,
     and (the disk database) of a replay of its journal from the start up to it;
   - at: before a rename, the old facts under the new name; past the cap, Too_old with the oldest group reached;
     an erased value reads missing, the view's erased set (on a fork, and on a disk database after its compaction);
   - groups: by, why's prefix, time, numbers and things against a filter of every group, page after page;
   - without: a view without some things is the rules' least model of the asserted facts that name none of them;
   - revert: a group's asserted changes undone, its derived facts following; a later change a conflict naming its
     group, partial leaving it; several groups at once; restore: a thing as it was at a group. *)

open Cepheus
module C = Check

let ok what = function Ok x -> x | Error e -> failwith (Printf.sprintf "%s: %s" what (Cepheus.message e))
let section s = Printf.printf "- history: %s\n%!" s

(* the facts of things (not the schema's), with their states: 1 asserted, 2 only derived *)
let states (v : Store.view) =
  C.F.fold
    (fun (e, p, x) acc ->
      let st = match Store.word v x with Some w -> Store.state v e p w | None -> 0 in
      (e, p, x, st) :: acc)
    (C.user_facts v) []
  |> List.sort compare

let rules_of (v : Store.view) = List.sort compare (List.map snd (Schema.rules v.schema))

let show l = String.concat " " (List.map (fun (e, p, x, st) -> Printf.sprintf "(%d %d %s %d)" e p (Value.to_string x) st) l)

type props = { name : int; score : int; tags : int; friend : int; known : int; big : int; best : int }

let declare_all db =
  let[@warning "-8"] [ name; score; tags; friend; known; big; best ] =
    ok "declare"
      (declare db
         [ prop "p/name" Ttext; prop "p/score" Tint; prop ~many:true "p/tags" Ttext; prop ~many:true "p/friend" Tlink;
           prop ~many:true "p/known" Tlink; prop "p/big" Tbool; prop ~many:true "p/best" Tlink ])
  in
  { name; score; tags; friend; known; big; best }

let knows ps = { name = "knows"; vars = 2; where = [ { e = Var 0; p = ps.friend; v = Var 1 } ]; ranges = []; head = Give { e = Var 1; p = ps.known; v = Var 0 } }
let big ps = { name = "big"; vars = 2; where = [ { e = Var 0; p = ps.score; v = Var 1 } ]; ranges = [ (1, Int 30, Int max_int) ]; head = Give { e = Var 0; p = ps.big; v = Val (Bool true) } }

let best ps =
  { name = "best"; vars = 2; where = [ { e = Var 0; p = ps.friend; v = Var 1 }; { e = Var 1; p = ps.big; v = Val (Bool true) } ]; ranges = [];
    head = Give { e = Var 0; p = ps.best; v = Var 1 } }

(* a random workload: [steps] writes on [db], the view after each kept by its group *)
let workload r db ps steps (seen : (int, Store.view) Hashtbl.t) =
  ignore (ok "define" (define db [ knows ps; big ps ]));
  Hashtbl.replace seen (view db).group (view db);
  let things = ref [||] in
  let pick () = !things.(Rng.int r (Array.length !things)) in
  let words = [| "red"; "blue"; "green"; "ochre" |] in
  for step = 1 to steps do
    let ops =
      if Array.length !things < 3 || Rng.int r 5 = 0 then
        [ Add (-1, ps.name, Text (Printf.sprintf "n%d" step)); Add (-1, ps.score, Int (Rng.int r 60)); Add (-1, ps.tags, Text words.(Rng.int r 4)) ]
      else
        let x = pick () in
        match Rng.int r 7 with
        | 0 -> [ Add (x, ps.score, Int (Rng.int r 60)) ]
        | 1 -> [ Add (x, ps.friend, Link (pick ())) ]
        | 2 -> (match values (view db) x ps.friend with y :: _ -> [ Retract (x, ps.friend, y) ] | [] -> [ Add (x, ps.friend, Link (pick ())) ])
        | 3 -> [ Add (x, ps.tags, Text words.(Rng.int r 4)); Add (x, ps.name, Text (Printf.sprintf "m%d" step)) ]
        | 4 -> (match values (view db) x ps.tags with t :: _ -> [ Retract (x, ps.tags, t) ] | [] -> [ Add (x, ps.tags, Text "new") ])
        | 5 -> [ Delete (x, "p") ]
        | _ -> [ Add (x, ps.score, Int (Rng.int r 60)); Add (pick (), ps.friend, Link x) ]
    in
    (match write db ~by:(Rng.int r 3) ~why:(Printf.sprintf "step %d" step) ops with
     | Ok rc -> List.iter (fun (_, e) -> things := Array.append !things [| e |]) rc.things
     | Error _ -> ());
    if step = steps / 3 then ignore (ok "define best" (define db [ best ps ]));
    if step = 2 * steps / 3 then ok "undefine big" (undefine db [ "big" ]);
    Hashtbl.replace seen (view db).group (view db)
  done

let compare_at what db (seen : (int, Store.view) Hashtbl.t) ~from ~replay =
  let newest = (view db).group in
  for n = from to newest do
    match at db n with
    | Error (`Too_old m) -> C.fail "%s: at %d: too old (%d)" what n m
    | Error (`Failed e) -> C.fail "%s: at %d: %s" what n (Cepheus.message e)
    | Ok past ->
      C.check (past.group = n) "%s: at %d: the view's group %d" what n past.group;
      (match Hashtbl.find_opt seen n with
       | Some v ->
         let a = states past and b = states v in
         C.check (a = b) "%s: at %d: the facts %s, expected %s" what n (show a) (show b);
         C.check (rules_of past = rules_of v) "%s: at %d: the rules of then" what n
       | None -> ());
      Option.iter (fun rp -> let b = states (rp n) in C.check (states past = b) "%s: at %d: as the journal replayed" what n) replay
  done

(* a fork whose history starts now: its first history request (at its own group) *)
let kept_fork () =
  let db = fork empty in
  ignore (at db (view db).group);
  db

let at_random seeds =
  section "at: every past group's view against the views it gave and a replay from the start";
  let limit = !Journal.segment_limit in
  Journal.segment_limit := 2048;
  for seed = 1 to seeds do
    let r = Rng.make seed in
    (* a fork of Empty *)
    let f = kept_fork () in
    let ps = declare_all f in
    let seen = Hashtbl.create 64 in
    workload r f ps 40 seen;
    compare_at (Printf.sprintf "seed %d: fork" seed) f seen ~from:(Resolve.empty.group) ~replay:None;
    (* a disk database, merged now and then *)
    let dir = C.tmpdir (Printf.sprintf "history-%d" seed) in
    let db = ok "open" (open_ dir) in
    let ps = declare_all db in
    let seen = Hashtbl.create 64 in
    workload r db ps 20 seen;
    ok "snapshot" (snapshot db);
    workload r db ps 20 seen;
    let id = Engine.read_meta Disk.real dir in
    let replay n =
      let v = ref (Store.empty ()) in
      Journal.read Disk.real (Filename.concat dir "journal") id (fun g -> if g.Group.n <= n then v := Resolve.replay !v g);
      !v
    in
    compare_at (Printf.sprintf "seed %d: disk" seed) db seen ~from:1 ~replay:(Some replay);
    close db;
    C.rmrf dir
  done;
  Journal.segment_limit := limit

(* a fork keeps its groups from its first history request on, not before: its plain writes keep nothing *)
let fork_lazy () =
  section "a fork's history: from its first request on";
  let db = fork empty in
  let[@warning "-8"] [ n ] = ok "declare" (declare db [ prop ~many:true "c/n" Tint ]) in
  let x = thing (ok "x" (write db [ Add (-1, n, Int 0) ])) (-1) in
  let before = (view db).group in
  for i = 1 to 3 do ignore (ok "w" (write db [ Add (x, n, Int i) ])) done;
  (* the groups kept, as a fork keeps them: none before a history request, then each *)
  let gs = match groups db any_group with Ok (gs, _) -> gs | Error _ -> [] in
  let k = History.kept_from 0 in
  List.iter (History.keep k) gs;
  C.check (k.past_n = 0) "lazy: plain fork writes keep no group (%d changes kept)" k.past_n;
  (match at db before with
   | Error (`Too_old m) -> C.check (m > before) "lazy: the history starts at the first request (group %d)" m
   | _ -> C.fail "lazy: a group before the first request reached");
  let start = (view db).group in
  ignore (ok "w" (write db [ Add (x, n, Int 9) ]));
  (match at db start with Ok v -> C.check (List.length (values v x n) = 4) "lazy: a group after the first request reached" | Error _ -> C.fail "lazy: refused after the first request")

let at_rename () =
  section "at: before a rename, the old facts under the new name";
  let db = kept_fork () in
  let[@warning "-8"] [ title ] = ok "declare" (declare db [ prop "doc/title" Ttext ]) in
  let x = thing (ok "a" (write db [ Add (-1, title, Text "first") ])) (-1) in
  let g = (view db).group in
  ok "rename" (migrate db [ Rename ("doc/title", "doc/heading") ]);
  ignore (ok "b" (write db [ Add (x, title, Text "second") ]));
  match at db g with
  | Ok past ->
    C.check (property past "doc/heading" = Some title && property past "doc/title" = None) "rename: the new name in the past view";
    C.check (values past x title = [ Text "first" ]) "rename: the old value under the new name"
  | Error _ -> C.fail "rename: at refused"

let at_cap () =
  section "at: past the cap, Too_old with the oldest group reached";
  let cap = !History.cap in
  History.cap := 10;
  let db = kept_fork () in
  let[@warning "-8"] [ n ] = ok "declare" (declare db [ prop ~many:true "c/n" Tint ]) in
  let x = thing (ok "x" (write db [ Add (-1, n, Int 0) ])) (-1) in
  let first = (view db).group in
  (* groups of 3 changes each: 10 changes undo 3 groups *)
  for i = 1 to 6 do ignore (ok "w" (write db [ Add (x, n, Int (3 * i)); Add (x, n, Int ((3 * i) + 1)); Add (x, n, Int ((3 * i) + 2)) ])) done;
  let newest = (view db).group in
  (match at db first with
   | Error (`Too_old m) -> C.check (m = newest - 3) "cap: the oldest reached is %d, expected %d" m (newest - 3)
   | Ok _ -> C.fail "cap: a view past the cap"
   | Error (`Failed e) -> C.fail "cap: %s" (Cepheus.message e));
  (match at db (newest - 3) with Ok v -> C.check (List.length (values v x n) = 1 + 9) "cap: the oldest view reached" | Error _ -> C.fail "cap: the oldest refused");
  (* a fork forgets its groups past the cap (and a quarter more) *)
  for i = 7 to 12 do ignore (ok "w" (write db [ Add (x, n, Int (3 * i)); Add (x, n, Int ((3 * i) + 1)); Add (x, n, Int ((3 * i) + 2)) ])) done;
  (match at db first with Error (`Too_old m) -> C.check (m > first) "cap: a fork forgot its oldest groups (%d)" m | _ -> C.fail "cap: a fork reached a forgotten group");
  History.cap := cap

let at_erased () =
  section "at: an erased value reads missing, the view's erased set";
  let check_db what db =
    let[@warning "-8"] [ pname; note ] = ok "declare" (declare db [ prop "person/name" Ttext; prop "note/text" Ttext ]) in
    let r = ok "w" (write db [ Add (-1, pname, Text "Zed Secret"); Add (-1, note, Text "kept note") ]) in
    let z = thing r (-1) in
    let g1 = (view db).group in
    ignore (ok "w2" (write db [ Add (z, pname, Text "Zed Newer") ]));
    let g2 = (view db).group in
    ignore (ok "erase" (write db [ Erase (z, "person") ]));
    (what, db, z, pname, note, g1, g2)
  in
  let verify (what, db, z, pname, note, g1, g2) =
    List.iter
      (fun g ->
        match at db g with
        | Ok past ->
          C.check (values past z pname = []) "%s: at %d: the erased name reads missing" what g;
          C.check (values past z note = [ Text "kept note" ]) "%s: at %d: the other kind's fact kept" what g;
          C.check past.erased "%s: at %d: erased set" what g
        | Error _ -> C.fail "%s: at %d refused" what g)
      [ g1; g2 ]
  in
  verify (check_db "fork" (kept_fork ()));
  let dir = C.tmpdir "history-erase" in
  let db = ok "open" (open_ dir) in
  let t = check_db "disk" db in
  verify t;
  ok "compact" (compact db);
  verify t;
  close db;
  let db = ok "open again" (open_ dir) in
  let what, _, z, pname, note, g1, g2 = t in
  verify (what ^ " reopened", db, z, pname, note, g1, g2);
  close db;
  C.rmrf dir

let groups_filters seeds =
  section "groups: by, why's prefix, time, numbers and things against a filter of every group";
  for seed = 1 to seeds do
    let r = Rng.make (seed + 500) in
    let run what db ~low =
      let ps = declare_all db in
      let seen = Hashtbl.create 64 in
      workload r db ps 30 seen;
      let every, next = ok "every" (groups db { any_group with limit = 1000 }) in
      let top = (view db).group in
      C.check (next = None && List.map (fun (g : Group.t) -> g.n) every = List.init (top - low + 1) (fun i -> top - i)) "%s: every group from %d, the newest first (%d)" what low (List.length every);
      for _ = 1 to 20 do
        let pick () = List.nth every (Rng.int r (List.length every)) in
        let g1 = pick () and g2 = pick () in
        let t1 = float_of_int (min g1.time g2.time) /. 1000. and t2 = float_of_int (max g1.time g2.time) /. 1000. in
        let things = match Rng.int r 3 with 0 -> [] | _ -> List.sort_uniq compare (List.filter_map (fun (c : Group.change) -> if c.e >= Schema.first_thing then Some c.e else None) (Array.to_list (pick ()).changes)) in
        let things = match things with x :: _ when Rng.bool r -> [ x ] | l -> l in
        let f =
          { by = (if Rng.bool r then Some (Rng.int r 3) else None); why_prefix = (if Rng.bool r then Some (if Rng.bool r then "step 1" else "step") else None);
            from_ = (if Rng.int r 3 = 0 then Some t1 else None); until = (if Rng.int r 3 = 0 then Some t2 else None);
            after = (if Rng.int r 3 = 0 then Some (Rng.int r 20) else None); before = (if Rng.int r 3 = 0 then Some (10 + Rng.int r 30) else None);
            things; limit = 1 + Rng.int r 5 }
        in
        let want =
          List.filter
            (fun (g : Group.t) ->
              (match f.by with Some b -> g.by = b | None -> true)
              && (match f.why_prefix with Some p -> String.starts_with ~prefix:p g.why | None -> true)
              && (match f.from_ with Some t -> float_of_int g.time >= t *. 1000. | None -> true)
              && (match f.until with Some t -> float_of_int g.time <= t *. 1000. | None -> true)
              && (match f.after with Some a -> g.n > a | None -> true)
              && (match f.before with Some b -> g.n < b | None -> true)
              && (f.things = [] || Array.exists (fun (c : Group.change) -> List.mem c.e f.things) g.changes))
            every
        in
        (* page after page, each at most the limit, from the [before] given back *)
        let rec pages before acc k =
          if k > 200 then (C.fail "%s: pages never end" what; List.rev acc)
          else
            let gs, next = ok "groups" (groups db { f with before }) in
            C.check (List.length gs <= f.limit) "%s: a page within its limit" what;
            match next with None -> List.rev_append acc gs | Some b -> pages (Some b) (List.rev_append gs acc) (k + 1)
        in
        let got = pages f.before [] 0 in
        C.check (List.map (fun (g : Group.t) -> g.n) got = List.map (fun (g : Group.t) -> g.n) want) "%s: the groups that pass (%d, expected %d)" what (List.length got) (List.length want);
        (* history: the groups of the things, their changes those things' only *)
        if things <> [] then begin
          let h, _ = ok "history" (history db things ~limit:1000 ~before:None) in
          let hw = List.filter (fun (g : Group.t) -> Array.exists (fun (c : Group.change) -> List.mem c.e things) g.changes) every in
          C.check (List.map (fun (g : Group.t) -> g.n) h = List.map (fun (g : Group.t) -> g.n) hw) "%s: history of the things" what;
          C.check (List.for_all (fun (g : Group.t) -> Array.for_all (fun (c : Group.change) -> List.mem c.e things) g.changes) h) "%s: history gives the things' changes only" what
        end
      done
    in
    run (Printf.sprintf "seed %d: fork" seed) (kept_fork ()) ~low:(Resolve.empty.group + 1);
    let dir = C.tmpdir (Printf.sprintf "history-groups-%d" seed) in
    let db = ok "open" (open_ dir) in
    run (Printf.sprintf "seed %d: disk" seed) db ~low:1;
    close db;
    C.rmrf dir
  done

(* the writes of [ops] on db, Ok or the error's text *)
let apply db ops = match write db ~why:"revert" ops with Ok _ -> Ok () | Error e -> Error (Cepheus.message e)

let revert_tests () =
  section "revert: a group's asserted changes undone, its derived facts following; a later change a conflict";
  let db = kept_fork () in
  let ps = declare_all db in
  ignore (ok "rules" (define db [ knows ps; big ps; best ps ]));
  let r = ok "people" (write db [ Add (-1, ps.name, Text "Ada"); Add (-1, ps.score, Int 10); Add (-2, ps.name, Text "Bo"); Add (-2, ps.score, Int 50) ]) in
  let a = thing r (-1) and b = thing r (-2) in
  let before = (view db).group in
  ignore (ok "g" (write db [ Add (a, ps.friend, Link b); Add (a, ps.score, Int 40); Add (a, ps.tags, Text "x"); Add (b, ps.tags, Text "y") ]));
  let g = (view db).group in
  let past = Result.get_ok (at db before) in
  let gs, _ = ok "groups" (groups db { any_group with after = Some (g - 1); before = Some (g + 1) }) in
  C.check (List.length gs = 1) "revert: the group read";
  (match revert_ops (view db) gs ~later:[] ~partial:false with
   | Ok (ops, rep) ->
     C.check (rep.reverted = 4 && rep.skipped = []) "revert: 4 facts put back (%d)" rep.reverted;
     (match apply db ops with
      | Ok () ->
        C.check (states (view db) = states past) "revert: the facts as before the group, derived ones too: %s, expected %s" (show (states (view db))) (show (states past))
      | Error m -> C.fail "revert: the write refused: %s" m)
   | Error e -> C.fail "revert: %s" (Cepheus.message e));
  (* a later change: a conflict naming its group; partial leaves it *)
  ignore (ok "g1" (write db [ Add (a, ps.score, Int 41); Add (a, ps.tags, Text "z") ]));
  let g1 = (view db).group in
  ignore (ok "g2" (write db [ Add (a, ps.score, Int 42) ]));
  let g2 = (view db).group in
  let gs, _ = ok "groups" (groups db { any_group with after = Some (g1 - 1); before = Some (g1 + 1) }) in
  let later, _ = ok "later" (history db [ a ] ~limit:100 ~before:None) in
  let later = List.filter (fun (h : Group.t) -> h.n > g1) later in
  (match revert_ops (view db) gs ~later ~partial:false with
   | Error (Conflict m) -> C.check (C.contains m (Printf.sprintf "group %d" g2)) "revert: the conflict names group %d: %s" g2 m
   | Ok _ -> C.fail "revert: a later change not seen"
   | Error e -> C.fail "revert: %s" (Cepheus.message e));
  (match revert_ops (view db) gs ~later ~partial:true with
   | Ok (ops, rep) ->
     C.check (rep.skipped = [ (a, ps.score, Int 41, g2) ] && rep.reverted = 1) "revert: partial skips the score, reverts the tag";
     (match apply db ops with
      | Ok () -> C.check (values (view db) a ps.score = [ Int 42 ] && not (List.mem (Value.Text "z") (values (view db) a ps.tags))) "revert: partial written"
      | Error m -> C.fail "revert: partial refused: %s" m)
   | Error e -> C.fail "revert: partial: %s" (Cepheus.message e));
  (* two groups at once, the newest first: the score back to what it was before both *)
  let s0 = values (view db) b ps.score in
  ignore (ok "h1" (write db [ Add (b, ps.score, Int 1) ]));
  let h1 = (view db).group in
  ignore (ok "h2" (write db [ Add (b, ps.score, Int 2) ]));
  let gs, _ = ok "groups" (groups db { any_group with after = Some (h1 - 1) }) in
  (match revert_ops (view db) gs ~later:[] ~partial:false with
   | Ok (ops, _) -> (match apply db ops with Ok () -> C.check (values (view db) b ps.score = s0) "revert: two groups at once" | Error m -> C.fail "revert: two groups: %s" m)
   | Error e -> C.fail "revert: two groups: %s" (Cepheus.message e));
  (* the schema's facts and the rules' are kept *)
  let gs, _ = ok "all" (groups db { any_group with limit = 1000 }) in
  let schema_groups = List.filter (fun (g : Group.t) -> Array.exists (fun (c : Group.change) -> c.e < Schema.first_thing) g.changes) gs in
  (match revert_ops (view db) schema_groups ~later:[] ~partial:true with
   | Ok (_, rep) -> C.check (rep.kept > 0) "revert: the schema's and the rules' facts kept (%d)" rep.kept
   | Error e -> C.fail "revert: schema: %s" (Cepheus.message e))

let restore_tests () =
  section "restore: a thing as it was at a group";
  let db = kept_fork () in
  let ps = declare_all db in
  ignore (ok "rules" (define db [ knows ps ]));
  let r = ok "a" (write db [ Add (-1, ps.name, Text "Ada"); Add (-1, ps.tags, Text "one"); Add (-1, ps.tags, Text "two"); Add (-2, ps.name, Text "Bo") ]) in
  let a = thing r (-1) and b = thing r (-2) in
  ignore (ok "f" (write db [ Add (a, ps.friend, Link b) ]));
  let n = (view db).group in
  ignore (ok "c1" (write db [ Add (a, ps.name, Text "Ada Lovelace"); Retract (a, ps.tags, Text "one"); Add (a, ps.tags, Text "three"); Retract (a, ps.friend, Link b) ]));
  ignore (ok "c2" (write db [ Add (b, ps.name, Text "Bo B") ]));
  let past = Result.get_ok (at db n) in
  let ops = restore_ops (view db) ~past [ a ] in
  (match apply db ops with
   | Ok () ->
     let mine v = List.filter (fun (e, _, _, _) -> e = a || e = b) (states v) in
     let want = List.filter (fun (e, _, _, _) -> e = a) (states past) and got = List.filter (fun (e, _, _, _) -> e = a) (states (view db)) in
     C.check (got = want) "restore: the thing's facts as then: %s, expected %s" (show got) (show want);
     C.check (values (view db) b ps.name = [ Text "Bo B" ]) "restore: another thing untouched";
     C.check (List.exists (fun (e, p, _, st) -> e = b && p = ps.known && st = 2) (mine (view db))) "restore: the derived fact back"
   | Error m -> C.fail "restore: refused: %s" m)

(* past views asked one after the other: what one leaves is freed before the next is made, once it is worth it *)
let past_tidied () =
  section "at: the garbage of the past views before is freed first";
  let after = !History.tidy_after in
  Fun.protect ~finally:(fun () -> History.tidy_after := after) @@ fun () ->
  let db = kept_fork () in
  let[@warning "-8"] [ m ] = ok "declare" (declare db [ prop ~many:true "t/n" Tint ]) in
  let a = thing (ok "a" (write db [ Add (-1, m, Int 0) ])) (-1) in
  let n = (view db).group in
  for i = 1 to 30 do ignore (ok "s" (write db [ Add (a, m, Int i) ])) done;
  let old = Weak.create 1 in
  let[@inline never] look () = match at db n with
    | Ok v -> C.check (values v a m = [ Int 0 ]) "tidy: the state as it was"; Weak.set old 0 (Some v)
    | Error _ -> C.fail "tidy: refused" in
  History.tidy_after := max_int;
  Atomic.set History.undone_since 0;
  look ();
  C.check (Atomic.get History.undone_since >= 30) "tidy: the changes undone are counted (%d)" (Atomic.get History.undone_since);
  C.check (Weak.check old 0) "tidy: below the bound, nothing is collected";
  History.tidy_after := 10;
  let first = Weak.create 1 in
  Weak.blit old 0 first 0 1;
  look ();
  C.check (not (Weak.check first 0)) "tidy: the view before is freed when the next is made";
  C.check (Atomic.get History.undone_since < 100) "tidy: counted anew (%d)" (Atomic.get History.undone_since)

(* a thing's history asked again and again, as a program does that says who wrote what it shows: the memory stays flat *)
let scans_tidied () =
  section "groups: 500 scans of a history keep the memory flat";
  let dir = C.tmpdir "history-scans" in
  let db = ok "open" (open_ dir) in
  let[@warning "-8"] [ m ] = ok "declare" (declare db [ prop ~many:true "t/n" Tint ]) in
  let a = thing (ok "a" (write db [ Add (-1, m, Int 0) ])) (-1) in
  for i = 1 to 30 do ignore (ok "s" (write db (List.init 400 (fun k -> Add ((if k = 0 then a else -k), m, Int ((400 * i) + k)))))) done;
  (* what a server holds, its cache of pages: the collector lets garbage reach a share of it *)
  let held = Array.init 150_000 (fun i -> Array.make 127 i) in
  Gc.compact ();
  let megabytes () = (Gc.quick_stat ()).heap_words / 131_072 in
  let before = megabytes () and most = ref 0 in
  (* as a server: other domains alive, each scan in a thread of its own *)
  let stop = Atomic.make false in
  let idle = List.init 3 (fun _ -> Domain.spawn (fun () -> while not (Atomic.get stop) do Thread.delay 0.005 done)) in
  let scan () =
    (match groups db { History.all with things = [ a ]; limit = 1000 } with
     | Ok (gs, None) -> C.check (List.length gs = 31) "scans: the groups of the thing (%d)" (List.length gs)
     | _ -> C.fail "scans: refused") in
  for _ = 1 to 500 do
    Thread.join (Thread.create scan ());
    most := max !most (megabytes ())
  done;
  Atomic.set stop true;
  List.iter Domain.join idle;
  C.check (Array.length (Sys.opaque_identity held) = 150_000) "scans: what is held stays";
  Printf.printf "history: 500 scans of 12,000 changes, the heap %d MB before, %d MB at most\n%!" before !most;
  C.check (!most <= before + 170) "scans: the heap went from %d to %d MB" before !most;
  close db;
  C.rmrf dir

(* a view without some things, against the definition: the rules' least model (Check.least, naive) of the asserted
   facts that name none of them; on a fork and on a disk database of a run and a delta *)
let without_random seeds =
  section "without: the rules' least model of what is written of the other things";
  let hidden = ref 0 and kept = ref 0 in
  for seed = 1 to seeds do
    let r = Rng.make (1000 + seed) in
    let try_on what db ps ~halfway =
      let seen = Hashtbl.create 64 in
      workload r db ps 30 seen;
      halfway ();
      workload r db ps 20 seen;
      let rules = [ knows ps; big ps; best ps ] in
      ignore (ok "define" (define db rules));
      let v = view db in
      let things = List.sort_uniq compare (List.map (fun (e, _, _, _) -> e) (states v)) in
      (* a fact both written and given by a rule *)
      (match List.find_opt (fun (_, p, _, st) -> p = ps.known && st = 2) (states v) with
       | Some (e, p, x, _) -> ignore (ok "known" (write db [ Add (e, p, x) ]))
       | None -> ());
      let v = view db in
      let before = states v in
      let few = List.filter (fun _ -> Rng.int r 4 = 0) things in
      List.iter
        (fun out ->
          let names (e, _, x) = List.mem e out || match x with Value.Link t -> List.mem t out | _ -> false in
          let left = List.filter_map (fun (e, p, x, st) -> if st = 1 && not (names (e, p, x)) then Some (e, p, x) else None) before in
          let model = C.least rules (C.F.of_list left) in
          let ops = match Without.plan v out with Ok p -> Without.ops p | Error _ -> C.fail "plan"; [] in
          C.check (List.length ops = List.length (List.filter (fun (e, p, x, st) -> st = 1 && names (e, p, x)) before)) "%s: each fact taken away once" what;
          let got = C.user_facts (ok "without" (without v out)) in
          C.check (C.F.equal got model) "%s without %s: %s" what (String.concat " " (List.map string_of_int out)) (C.show_diff got model);
          C.check (not (C.F.exists names got)) "%s: a thing left out is named" what;
          hidden := !hidden + List.length before - C.F.cardinal got;
          kept := !kept + C.F.cardinal got;
          C.check (states (view db) = before) "%s: the database as it was" what)
        [ []; few; List.filteri (fun i _ -> i < 1) things; things ]
    in
    let f = fork empty in
    try_on (Printf.sprintf "seed %d: fork" seed) f (declare_all f) ~halfway:ignore;
    let dir = C.tmpdir (Printf.sprintf "without-%d" seed) in
    let db = ok "open" (open_ dir) in
    try_on (Printf.sprintf "seed %d: disk" seed) db (declare_all db) ~halfway:(fun () -> ok "snapshot" (snapshot db));
    close db;
    C.rmrf dir
  done;
  C.check (!hidden > 0 && !kept > 0) "without: something was left out (%d facts) and something stayed (%d)" !hidden !kept

let without_edges () =
  section "without: a schema's number, a thing with no fact, the cap, a class of equal things, a retired property";
  let db = fork empty in
  let[@warning "-8"] [ mail; likes ] = ok "declare" (declare db [ prop "p/mail" Ttext; prop ~many:true "p/likes" Tlink ]) in
  let rc = ok "w" (write db [ Add (-1, mail, Text "m"); Add (-2, mail, Text "m"); Add (-1, likes, Link (-3)); Add (-3, mail, Text "z"); Add (-3, likes, Link (-3)) ]) in
  let a = thing rc (-1) and b = thing rc (-2) and z = thing rc (-3) in
  let v = view db in
  C.check (match without v [ mail ] with Error (Invalid _) -> true | _ -> false) "a property: invalid";
  C.check (match without v [ 3 ] with Error (Invalid _) -> true | _ -> false) "a system thing: invalid";
  let ops ?cap ?outside l = match Without.plan ?cap ?outside v l with Ok p -> List.length (Without.ops p) | Error _ -> -1 in
  C.check (ops [ z + 50 ] = 0 && ops [] = 0 && states (ok "none" (without v [])) = states v) "nothing said, nothing taken away";
  C.check (ops [ z; z ] = 3) "a thing linked to itself: each fact once";
  C.check (match Without.plan ~cap:2 v [ z ] with Error (Too_many 2) -> true | _ -> false) "past the cap: too many";
  C.check (ops ~cap:3 [ z ] = 3) "at the cap: made";
  C.check (match without v (List.init (Without.max_things + 1) Fun.id) with Error (Invalid m) -> C.contains m "1000000 things at most" | _ -> false) "past the things a view is made without: refused before they are looked at";
  C.check (match without ~outside:[ likes ] v [ z ] with Error (Invalid m) -> C.contains m "p/likes names things of this database only" | _ -> false) "outside: a link of this database's things: invalid";
  (* a and b one by their mail: without b, a is itself again, its own facts there *)
  ignore (ok "one mail" (define db [ { name = "one"; vars = 3; where = [ { e = Var 0; p = mail; v = Var 2 }; { e = Var 1; p = mail; v = Var 2 } ]; ranges = []; head = Give { e = Var 0; p = Schema.p_same; v = Var 1 } } ]));
  let v = view db in
  C.check (List.mem b (same v a)) "a and b are one";
  let f = fork (ok "without b" (without v [ b ])) in
  C.check (same (view f) a = [ a ]) "without b, a is itself";
  C.check (values (view f) a mail = [ Text "m" ] && values (view f) a likes = [ Link z ]) "a's own facts stay";
  C.check (values (view f) b mail = []) "nothing is said of b";
  (* a retired property is read by nothing: its facts are no obstacle *)
  let db = fork empty in
  let[@warning "-8"] [ n; m ] = ok "declare" (declare db [ prop "q/n" Tint; prop "q/m" Tint ]) in
  let x = thing (ok "x" (write db [ Add (-1, n, Int 1); Add (-1, m, Int 2) ])) (-1) in
  ok "drop" (migrate db [ Drop "q/n" ]);
  (match without (view db) [ x ] with
   | Ok v -> C.check (values v x m = []) "a thing with a dropped property left out"
   | Error e -> C.fail "retired: %s" (Cepheus.message e));
  (* nothing is deleted: a link that names a kind, to a thing that stops being of it with what is taken away *)
  List.iter
    (fun od ->
      let db = fork empty in
      let[@warning "-8"] [ title; parent; body; on ] =
        ok "kinds" (declare db [ prop "page/title" Ttext; prop "page/parent" Tlink; prop "note/body" Ttext; prop "note/on" Tlink ]) in
      ok "to" (link_to db [ (parent, "page", Refuse); (on, "page", od) ]);
      let rc = ok "pages" (write db [ Add (-1, title, Text "Secret"); Add (-2, parent, Link (-1)); Add (-3, body, Text "seen"); Add (-3, on, Link (-2)) ]) in
      let secret = thing rc (-1) and page = thing rc (-2) and note = thing rc (-3) in
      match without (view db) [ secret ] with
      | Ok v -> C.check (values v note body = [ Text "seen" ] && values v note on = [ Link page ] && values v page parent = []) "a note of a page whose only fact was its link: there, whole"
      | Error e -> C.fail "a link's onDelete refused the view: %s" (Cepheus.message e))
    [ Refuse; Cascade; Clear ];
  section "without: constraints, rules that name a thing, links outside";
  let db = fork empty in
  let[@warning "-8"] [ a; fine; tag; by ] = ok "declare" (declare db [ prop ~many:true "b/a" Ttext; prop ~many:true "b/ok" Tlink; prop ~many:true "b/tag" Tlink; prop ~many:true "b/by" Tlink ]) in
  let pat e p v : pattern = { e; p; v } in
  let must = { name = "must-ok"; vars = 3; where = [ pat (Var 0) a (Var 1); pat (Var 0) (Rules.absent 0 fine) (Var 2) ]; ranges = []; head = Never } in
  ignore (ok "never" (define db [ must ]));
  let rc = ok "w" (write db [ Add (-1, a, Text "Secret"); Add (-1, fine, Link (-1)); Add (-2, a, Text "seen"); Add (-2, fine, Link (-1)); Add (-3, a, Text "c"); Add (-3, fine, Link (-3)) ]) in
  let secret = thing rc (-1) and x = thing rc (-2) and c = thing rc (-3) in
  ignore (ok "rules" (define db
    [ { name = "in-head"; vars = 1; where = [ pat (Var 0) a (Val (Text "seen")) ]; ranges = []; head = Give (pat (Var 0) tag (Thing secret)) };
      { name = "of-it"; vars = 1; where = [ pat (Var 0) a (Val (Text "seen")) ]; ranges = []; head = Give (pat (Thing secret) tag (Var 0)) };
      { name = "not-it"; vars = 2; where = [ pat (Var 0) a (Var 1); pat (Var 0) (Rules.absent 0 fine) (Thing secret) ]; ranges = []; head = Give (pat (Var 0) by (Var 0)) };
      { name = "other"; vars = 2; where = [ pat (Var 0) a (Var 1) ]; ranges = []; head = Give (pat (Var 0) tag (Var 0)) } ]));
  let v = ok "a constraint broken by what is gone" (without (view db) [ secret ]) in
  C.check (values v secret tag = [] && values v x tag = [ Link x ]) "a rule whose head names it is left out, the others stay";
  C.check (values v c by = [] && values v x by = []) "and one whose Not names it: no absence of the view's own";
  C.check (List.map (fun (_, (n, _)) -> n) (Schema.rules v.schema) |> List.sort compare = [ "must-ok"; "other" ]) "the rules left";
  let f = fork v in
  C.check (Result.is_ok (write f [ Add (c, a, Text "more") ])) "an operation that breaks nothing is written beside what the view breaks";
  C.check (match write f [ Add (-1, a, Text "alone") ] with Error (Invalid m) -> C.contains m "constraint must-ok" | _ -> false) "one that breaks the constraint itself is refused";
  C.check (match write f [ Retract (c, fine, Link c) ] with Error (Invalid _) -> true | _ -> false) "and one that takes away what kept it";
  ignore (ok "mark" (write db [ Add (by, Schema.p_outside, Bool true); Add (x, by, Link secret) ]));
  C.check (values (ok "outside" (without ~outside:[ by ] (view db) [ secret ])) x by = [ Link secret ]) "a link outside is left as it is";
  C.check (values (ok "default" (without (view db) [ secret ])) x by = []) "and taken away by default"

let () =
  let seeds = ref 6 in
  Arg.parse [ ("--seeds", Arg.Set_int seeds, "N random workloads") ] ignore "history [--seeds N]";
  at_random !seeds;
  fork_lazy ();
  at_rename ();
  at_cap ();
  past_tidied ();
  scans_tidied ();
  at_erased ();
  groups_filters (max 1 (!seeds / 2));
  without_random !seeds;
  without_edges ();
  revert_tests ();
  restore_tests ();
  C.finish "history"
