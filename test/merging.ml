(* The writes beside a background merge (Engine.writer), on real files, the merge's file held by a gate at its first
   write, so that each case stands still where it must be looked at:
   - a large group (Resolve.large_min) beside a merge: it is confirmed, and the writes behind it, while the merge
     runs, in the order they were sent; what a SIGKILL would leave at that moment opens with every one of them; so
     does the past, and the database after the switch and a reopen;
   - its frames: one large group a frame at most, and a replica that applies them holds the same facts;
   - few changes of long texts bring a merge (Engine.compact_bytes), and past their share of the memory the writes
     wait for it (Engine.room), and go on after it;
   - a merge brought by its texts' bytes alone compacts no erasure (Engine.due_merges), one by its changes does, and
     so do several by their bytes once their changes together would have brought one.
   Usage: merging.exe [DIR] *)

open Cepheus
module C = Check

let dir =
  let tmp = try Sys.getenv "CEPHEUS_TMP" with Not_found -> Filename.get_temp_dir_name () in
  Filename.concat tmp (Printf.sprintf "cepheus-merging-%d" (Unix.getpid ()))

let sh fmt = Printf.ksprintf (fun c -> if Sys.command c <> 0 then failwith c) fmt
let section s = Printf.printf "%s\n%!" s
let ok = function Ok x -> x | Error e -> failwith (Engine.message e)

let until ?(limit = 30.) f =
  let t0 = Unix.gettimeofday () in
  let rec go () = f () || (Unix.gettimeofday () -. t0 < limit && (Unix.sleepf 0.002; go ())) in
  go ()

(* ---- the gate ---- *)

type gate = { m : Mutex.t; c : Condition.t; mutable shut : bool; mutable waits : int }

let gate () = { m = Mutex.create (); c = Condition.create (); shut = false; waits = 0 }
let set g shut = Mutex.protect g.m (fun () -> g.shut <- shut; Condition.broadcast g.c)

let pass g =
  Mutex.protect g.m (fun () ->
      if g.shut then begin
        g.waits <- g.waits + 1;
        while g.shut do Condition.wait g.c g.m done;
        g.waits <- g.waits - 1
      end)

let waits g = Mutex.protect g.m (fun () -> g.waits > 0)

(* the real disk: the writes of a run's file wait at [runs], the fsyncs of the journal at [syncs] *)
let gated runs syncs =
  let d = Disk.real in
  let fm = Mutex.create () and kinds = Hashtbl.create 16 in
  let kind fd = Mutex.protect fm (fun () -> Hashtbl.find_opt kinds fd) in
  { d with
    openf =
      (fun f w ->
        let fd = d.openf f w in
        Mutex.protect fm (fun () -> Hashtbl.replace kinds fd (Filename.basename (Filename.dirname f)));
        fd);
    pwrite = (fun fd a b c e -> if kind fd = Some "snapshots" then pass runs; d.pwrite fd a b c e);
    fsync = (fun fd -> if kind fd = Some "journal" then pass syncs; d.fsync fd) }

let send (l : Engine.live) ops =
  let r = Engine.request (ops, 0, "") in
  C.check (Engine.submit l (Write r)) "a write is taken";
  r

let answer (r : Engine.req) = Mutex.protect r.rm (fun () -> r.res)

let wait (r : Engine.req) =
  Mutex.protect r.rm (fun () -> while r.res = None do Condition.wait r.rc r.rm done);
  (ok (Option.get r.res)).group

let facts (l : Engine.live) = C.facts_of_view (Atomic.get l.e.published)

let with_sizes ~changes ~large f =
  let cmin = !Engine.compact_min and lmin = !Resolve.large_min in
  Engine.compact_min := changes;
  Resolve.large_min := large;
  Fun.protect ~finally:(fun () -> Engine.compact_min := cmin; Resolve.large_min := lmin) f

let fresh name =
  let d = Filename.concat dir name in
  sh "rm -rf %s && mkdir -p %s" (Filename.quote d) (Filename.quote d);
  d

let () =
  section "a large group beside a merge: confirmed while it runs, in order, whatever comes after";
  with_sizes ~changes:300 ~large:100 @@ fun () ->
  let d = fresh "beside" and runs = gate () and syncs = gate () in
  let disk = gated runs syncs in
  let db = Result.get_ok (open_on disk d) in
  let[@warning "-8"] (Ok [ k; t ]) = declare db [ prop "k" Tint; prop ~many:true "t" Ttext ] in
  close db;
  let l = Engine.start (ok (Engine.open_ disk d)) in
  let one i = [ Resolve.Add (-1, k, Value.Int i); Add (-1, t, Text (string_of_int i)) ] in
  let first = (ok (Engine.write l (one 0) 0 "")).things |> List.hd |> snd in
  (* a large group that also takes back: it never takes the path of loads *)
  let big n = Resolve.Retract (first, t, Text (Printf.sprintf "none%d" n)) :: List.init 400 (fun i -> Resolve.Add (first, t, Value.Text (Printf.sprintf "%d-%d" n i))) in
  (* and one of new things only, which does when no merge runs *)
  let load n = List.init 150 (fun i -> Resolve.Add (-(i + 1), k, Value.Int ((1000 * n) + i))) in
  set runs true;
  let i = ref 0 in
  C.check (until (fun () -> incr i; ignore (ok (Engine.write l (one !i) 0 "")); waits runs)) "a merge starts";
  (* more changes than those sent beside it: they are no load (the section after this one) *)
  Engine.compact_min := 5000;
  let merged = Atomic.get Engine.merges and before = (Atomic.get l.e.published).group in
  (* sent while an fsync is held, so that what may share a frame does *)
  set syncs true;
  let sent = List.map (send l) [ one 1; load 1; one 2; big 1; load 2; one 3; big 2; one 4 ] in
  Unix.sleepf 0.2;
  set syncs false;
  C.check (until ~limit:10. (fun () -> List.for_all (fun r -> answer r <> None) sent)) "every write answered while the merge is held";
  C.check (waits runs && Atomic.get Engine.merges = merged) "the merge still runs";
  if waits runs then begin
    let groups = List.map (fun r -> match answer r with Some (Ok (x : Engine.receipt)) -> x.group | _ -> -1) sent in
    C.check (groups = List.init 8 (fun i -> before + 1 + i)) "their groups in the order sent: %s after %d" (String.concat " " (List.map string_of_int groups)) before;
    (* the files as a SIGKILL would leave them now *)
    let now = facts l in
    sh "cp -r %s %s && rm -f %s" (Filename.quote d) (Filename.quote (d ^ "-killed")) (Filename.quote (d ^ "-killed/lock"));
    let e = ok (Engine.open_ Disk.real (d ^ "-killed")) in
    C.check (e.working.group = before + 8) "killed beside the merge: group %d, not %d" (before + 8) e.working.group;
    C.check (C.F.equal (C.facts_of_view e.working) now) "killed beside the merge: the same facts";
    Engine.close e
  end;
  (* a second large group once the first merge is done but not switched to, and small ones all along *)
  set runs false;
  let more = List.init 60 (fun i -> if i mod 10 = 3 then big (10 + i) else one (100 + i)) in
  let rs = List.map (send l) more in
  let gs = List.map wait rs in
  C.check (gs = List.init 60 (fun i -> before + 9 + i)) "the writes after it, in order";
  C.check (until (fun () -> ignore (ok (Engine.write l (one 7) 0 "")); Atomic.get Engine.merges > merged)) "the merge is switched to";
  let last = facts l in
  Engine.stop l;
  let db = Result.get_ok (open_ d) in
  C.check (C.F.equal (C.facts_of_view (view db)) last) "reopened: the same facts";
  (* a past view over the merges: the state before the first large group, and after it *)
  (match at db before, at db (before + 2) with
   | Ok a, Ok b ->
     C.check (things a k (Int 1000) = [] && List.length (things b k (Int 1000)) = 1 && things b k (Int 2000) = []) "past views on each side of a large group"
   | _ -> C.fail "past views");
  close db;
  (* the frames, as a replica takes them *)
  let p = ok (Engine.open_ Disk.real d) in
  let r = ok (Engine.open_ ~id_source:(fun _ -> p.id) ~bootstrap:false Disk.real (fresh "replica")) in
  let c = Journal.cursor Disk.real (Filename.concat d "journal") p.id ~next:1 in
  let worst = ref 0 and shared = ref 0 in
  Journal.frames c ~upto:p.working.group (fun ~first ~count ~crc:_ body len ->
      let f = { Engine.first; count; body = Bytes.sub body 0 len; len } in
      let gs = ok (Engine.decode_frame f) in
      let large = List.length (List.filter Engine.large_group gs) in
      worst := max !worst large;
      if large = 1 && count > 1 then incr shared;
      let b = ok (Engine.prepare_apply r f gs) in
      Array.iter (fun x -> ignore (ok x)) (Engine.commit r b));
  C.check (!worst = 1) "one large group a frame at most: %d" !worst;
  C.check (!shared > 0) "small groups share a large one's frame";
  C.check (C.F.equal (C.facts_of_view r.working) (C.facts_of_view p.working)) "the replica holds the same facts";
  Engine.close p;
  Engine.close r;
  (* two large groups in one frame, as a primary of before could write: applied *)
  let p = ok (Engine.open_ Disk.real d) and r = ok (Engine.open_ Disk.real (Filename.concat dir "replica")) in
  let g = p.working.group in
  List.iter (fun n -> Array.iter (fun x -> ignore (ok x)) (Engine.commit p (Engine.prepare p [| load n, 0, "" |]))) [ 50; 51 ];
  let body = Buffer.create 4096 in
  Journal.read_after Disk.real (Filename.concat d "journal") p.id g (fun x -> Group.encode body x);
  let f = { Engine.first = g + 1; count = 2; body = Buffer.to_bytes body; len = Buffer.length body } in
  (match Engine.prepare_apply r f (ok (Engine.decode_frame f)) with
   | Ok b -> Array.iter (fun x -> ignore (ok x)) (Engine.commit r b)
   | Error e -> C.fail "a frame of two large groups: %s" (Engine.message e));
  C.check (C.F.equal (C.facts_of_view r.working) (C.facts_of_view p.working)) "a frame of two large groups: the same facts";
  Engine.close p;
  Engine.close r

let with_bytes n f =
  let b = !Engine.compact_bytes and r = !Engine.room in
  Engine.compact_bytes := n;
  Engine.room := 4;
  Fun.protect ~finally:(fun () -> Engine.compact_bytes := b; Engine.room := r) f

let () =
  section "a load of large groups beside a merge waits for it, then each is merged at once";
  (* the case, the bytes that bring a merge (the share is four times that), the groups, the additions of each, their
     texts, the groups that may go beside the merge at most *)
  List.iter
    (fun (name, bytes, groups, n, text, beside) ->
      with_bytes bytes @@ fun () ->
      with_sizes ~changes:2000 ~large:200 @@ fun () ->
      let d = fresh name and runs = gate () and syncs = gate () in
      let disk = gated runs syncs in
      let db = Result.get_ok (open_on disk d) in
      let[@warning "-8"] (Ok [ k; t ]) = declare db [ prop "k" Tint; prop "t" Ttext ] in
      close db;
      let l = Engine.start (ok (Engine.open_ disk d)) in
      let load g = List.init n (fun i -> if text = 0 then Resolve.Add (-(i + 1), k, Value.Int ((g * n) + i)) else Add (-(i + 1), t, Text (Printf.sprintf "%0*d" text ((g * n) + i)))) in
      set runs true;
      let i = ref 0 in
      C.check (until (fun () -> incr i; ignore (ok (Engine.write l (List.init 100 (fun j -> Resolve.Add (-(j + 1), k, Value.Int (-j)))) 0 "")); waits runs)) "%s: a merge starts" name;
      let merged = Atomic.get l.e.merged_runs in
      let sent = List.init groups (fun g -> send l (load g)) in
      let count () = List.length (List.filter (fun r -> answer r <> None) sent) in
      Unix.sleepf 0.5;
      C.check (count () = beside) "%s: beside the held merge, %d groups of %d additions, not %d" name beside n (count ());
      set runs false;
      let gs = List.map wait sent in
      C.check (gs = List.init groups (fun i -> List.hd gs + i)) "%s: their groups in the order sent" name;
      (* merged at once: nothing of the load is in the delta, and no merge ran for it but the one it waited for *)
      C.check (l.e.working.delta.dn = 0 && Atomic.get l.e.merged_runs = merged + 1) "%s: %d changes in the delta, %d merges" name l.e.working.delta.dn (Atomic.get l.e.merged_runs - merged);
      let v = Atomic.get l.e.published in
      C.check (List.length (things v k (Int 0)) >= if text = 0 then 1 else 0) "%s: the first group is there" name;
      let last = facts l in
      Engine.stop l;
      let db = Result.get_ok (open_ d) in
      C.check (C.F.equal (C.facts_of_view (view db)) last) "%s: reopened, the same facts" name;
      close db)
    [ "larger than half a merge's changes", 64 lsl 20, 3, 1100, 0, 0;
      "two within half of them, then no more", 64 lsl 20, 5, 450, 0, 2;
      (* 2,000 changes of 330 bytes and one group of 500 x (760 + 1000): room for 2 MiB *)
      "past the share by their texts", 1 lsl 19, 3, 500, 1000, 1 ]

let long n i = Value.Text (Printf.sprintf "%d %s" i (String.make n 'x'))

let () =
  section "long texts: few changes bring a merge, and past their share the writes wait for it";
  with_bytes (1 lsl 20) @@ fun () ->
  let d = fresh "texts" and runs = gate () and syncs = gate () in
  let disk = gated runs syncs in
  let db = Result.get_ok (open_on disk d) in
  let[@warning "-8"] (Ok [ body ]) = declare db [ prop "line/body" Ttext ] in
  close db;
  let l = Engine.start (ok (Engine.open_ disk d)) in
  let x = snd (List.hd (ok (Engine.write l [ Add (-1, body, long 10 0) ] 0 "")).things) in
  let merged = Atomic.get Engine.merges in
  let n = 100_000 in
  for i = 1 to 100 do ignore (ok (Engine.write l [ Add (x, body, long n i) ] 0 "")) done;
  C.check (until (fun () -> Atomic.get Engine.merges > merged)) "100 texts of 100 KB bring a merge";
  C.check (until (fun () -> ignore (ok (Engine.write l [ Add (x, body, long 10 1) ] 0 "")); l.merging = None && Engine.delta_bytes l.e.working < 1 lsl 20)) "merges until the delta is small";
  (* the merge held: the writes go on up to their share, then wait, and none is lost *)
  set runs true;
  let sent = List.init 100 (fun i -> send l [ Add (x, body, long n (1000 + i)) ]) in
  C.check (until (fun () -> waits runs)) "a merge starts";
  let count () = List.length (List.filter (fun r -> answer r <> None) sent) in
  let c = ref (-1) in
  ignore (until (fun () -> let k = count () in let same = k = !c in c := k; Unix.sleepf 0.3; same));
  C.check (!c >= 20 && !c <= 45) "beside a held merge, %d writes of 100 KB answered, the others wait (room for 4 MiB)" !c;
  set runs false;
  let gs = List.map wait sent in
  C.check (gs = List.init 100 (fun i -> List.hd gs + i)) "the others after it, in order";
  C.check (values (Atomic.get l.e.published) x body = [ long n 1099 ]) "the last text is the last sent";
  Engine.stop l;
  let db = Result.get_ok (open_ d) in
  C.check (values (view db) x body = [ long n 1099 ]) "reopened: the last text";
  C.check (Engine.delta_bytes (view db) < 2 lsl 20) "an open merges a long tail by its bytes too";
  close db

let () =
  section "an erasure is compacted after a merge its changes brought, not one its texts' bytes did";
  with_bytes (1 lsl 20) @@ fun () ->
  with_sizes ~changes:500 ~large:20_000 @@ fun () ->
  let d = fresh "erase" in
  let db = Result.get_ok (open_ d) in
  let[@warning "-8"] (Ok [ body; n ]) = declare db [ prop "line/body" Ttext; prop "small/n" Tint ] in
  close db;
  let l = Engine.start (ok (Engine.open_ Disk.real d)) in
  let make () = snd (List.hd (ok (Engine.write l [ Add (-1, body, long 10 0) ] 0 "")).things) in
  let x = make () and y = make () in
  let brought m = until (fun () -> ignore (ok (Engine.write l [ Add (x, body, long 10 1) ] 0 "")); l.merging = None && Atomic.get l.e.merged_runs > m) in
  ignore (ok (Engine.write l [ Erase (y, "line") ] 0 ""));
  let merged = Atomic.get l.e.merged_runs in
  for i = 1 to 40 do ignore (ok (Engine.write l [ Add (x, body, long 100_000 i) ] 0 "")) done;
  C.check (brought merged) "their bytes bring a merge";
  C.check (l.e.erasures <> []) "the erasure waits for more";
  let merged = Atomic.get l.e.merged_runs in
  for g = 1 to 6 do ignore (ok (Engine.write l (List.init 100 (fun i -> Resolve.Add (-(i + 1), n, Value.Int ((100 * g) + i)))) 0 "")) done;
  C.check (brought merged) "changes bring a merge";
  C.check (until (fun () -> l.e.erasures = [])) "the erasure is compacted after it";
  (* the bytes bring every merge, and their changes count together *)
  ignore (ok (Engine.write l [ Erase (make (), "line") ] 0 ""));
  let runs = Atomic.get l.e.merged_runs in
  let i = ref 0 in
  let compacted = until (fun () -> incr i; ignore (ok (Engine.write l [ Add (x, body, long 10_000 !i) ] 0 "")); l.e.erasures = [] || !i = 1000) && l.e.erasures = [] in
  C.check (compacted && !i > 200)
    "the merges the bytes brought took 500 changes: the erasure is compacted after %d writes" !i;
  C.check (Atomic.get l.e.merged_runs - runs > 2) "by several merges: %d" (Atomic.get l.e.merged_runs - runs);
  Engine.stop l

let () =
  sh "rm -rf %s" (Filename.quote dir);
  C.finish "merging"
