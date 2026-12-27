(* One large group beside small writes, and the server's memory while large texts are edited.

     lbench.exe stall SOCKET TOKEN [OPS] [ROUNDS] [BYTES] [BEFORE] [BETWEEN]   a page of 10,000 blocks
        of BYTES bytes filled, BEFORE groups of 1,000 facts, BETWEEN more of them each round (205: past a merge's start), then a group of OPS operations (retract
        and add again) each round, a merge started just before it; a second process writes small groups all the while:
        their median, 99th percentile and worst, before and during
     lbench.exe edits SOCKET TOKEN PID [GROUPS] [LINES] [BYTES]   GROUPS edits of a page of LINES lines of BYTES bytes,
        200 lines a group; the resident memory of PID each 50 groups
     lbench.exe page SOCKET TOKEN PID [ROUNDS] [LINES] [BYTES]   a page filled, emptied by one group, erased by another,
        ROUNDS times, small writes beside; the resident memory of PID
     lbench.exe load SOCKET TOKEN [GROUPS] [OPS]   large groups of new things, one after the other
     lbench.exe small SOCKET TOKEN [SECONDS]   small writes and reads alone, a line of numbers for an A/B *)
open Cepheus
open Cepheus_server

let now = Unix.gettimeofday
let conn sock tok = match Client.connect (Client.Unix_socket sock) tok with Ok c -> c | Error m -> failwith m
let ok = function Ok x -> x | Error (e : Client.error) -> failwith (e.code ^ ": " ^ e.message)
let p ?(many = false) ?(unique = false) name typ = { Schema.name; typ; many; unique }

let props =
  [ p "page/version" Value.Tint; p ~unique:true "block/key" Value.Ttext; p "block/page" Value.Tlink; p "block/order" Value.Ttext;
    p "block/kind" Value.Ttext; p "block/runs" Value.Ttext; p "block/words" Value.Ttext; p "step/page" Value.Tlink; p "step/body" Value.Ttext;
    p "step/version" Value.Tint; p "small/n" Value.Tint; p "small/text" Value.Ttext ]

type s = { c : Client.t; db : Client.db; ps : int array }

let opened sock tok =
  let c = conn sock tok in
  let db, ps = ok (Client.declare c ~searches:[ "block/words", "fr" ] "main" props) in
  { c; db; ps = Array.of_list ps }

(* line [n] at its [k]-th edit: few different words, so that the search's entries do not bring a merge early *)
let line n k size =
  let h = Printf.sprintf "%d v%d " n k and w = "mots de la ligne longue " in
  h ^ String.init (max 0 (size - String.length h)) (fun i -> w.[i mod String.length w])

(* a page of [n] lines: its thing and its lines' *)
let page s n size =
  let t = Resolve.(fun e i x -> Add (e, s.ps.(i), x)) in
  let pg = snd (List.hd (ok (Client.write s.c s.db [ t (-1) 0 (Value.Int 0) ])).things) in
  let out = ref [] in
  let per = max 1 (min 200 (400_000 / size)) in
  let k = ref 0 in
  while !k < n do
    let m = min per (n - !k) in
    let ops =
      List.concat
        (List.init m (fun j ->
             let i = !k + j in
             let e = -(j + 1) and x = line i 0 size in
             [ t e 1 (Value.Text (Printf.sprintf "%d/b%d" pg i)); t e 2 (Value.Link pg); t e 3 (Value.Text (Printf.sprintf "a%06d" i));
               t e 4 (Value.Text "paragraph"); t e 5 (Value.Text ("[{\"Text\":\"" ^ x ^ "\"}]")); t e 6 (Value.Text x) ]))
    in
    let r = ok (Client.write s.c s.db ops) in
    out := List.rev_map snd (List.sort (fun (a, _) (b, _) -> compare b a) r.things) :: !out;
    k := !k + m
  done;
  pg, Array.of_list (List.concat (List.rev_map List.rev !out))

let show what l =
  let a = Array.of_list l in
  Array.sort compare a;
  let n = Array.length a in
  if n > 0 then Printf.printf "%s n %d median %.1f p99 %.1f worst %.1f ms\n%!" what n (1e3 *. a.(n / 2)) (1e3 *. a.(n * 99 / 100)) (1e3 *. a.(n - 1))

(* small writes until [stop], each with its start and time *)
let small s stop =
  let l = ref [] and n = ref 0 in
  let e = snd (List.hd (ok (Client.write s.c s.db [ Resolve.Add (-1, s.ps.(10), Value.Int 0) ])).things) in
  while not (stop ()) do
    incr n;
    let t = now () in
    ignore (ok (Client.write s.c s.db [ Resolve.Add (e, s.ps.(10), Value.Int !n); Add (e, s.ps.(11), Value.Text (string_of_int !n)) ]));
    l := (t, now () -. t) :: !l;
    Unix.sleepf 0.002
  done;
  !l

let rss pid =
  let v k = try
      let l = In_channel.with_open_bin (Printf.sprintf "/proc/%s/status" pid) In_channel.input_all |> String.split_on_char '\n' |> List.find (String.starts_with ~prefix:k) in
      Scanf.sscanf (String.sub l (String.length k) (String.length l - String.length k)) ": %d" (fun x -> x / 1024) with Not_found -> 0 in
  v "VmRSS", v "VmHWM", v "RssAnon"

let () =
  let arg i d = if Array.length Sys.argv > i then int_of_string Sys.argv.(i) else d in
  let sock = Sys.argv.(2) and tok = Sys.argv.(3) in
  match Sys.argv.(1) with
  | "stall" ->
    let nops = arg 4 40_000 and rounds = arg 5 3 in
    let s = opened sock tok in
    let n = 10_000 in
    let _, lines = page s n (arg 6 100) in
    (* the changes a merge starts at, less some *)
    let fill k = for i = 0 to k - 1 do ignore (ok (Client.write s.c s.db (List.init 1000 (fun j -> Resolve.Add (-(j + 1), s.ps.(11), Value.Text (Printf.sprintf "f%d-%d-%f" i j (now ()))))))) done in
    fill (arg 7 0);
    let r, w = Unix.pipe ~cloexec:true () in
    let child = Unix.create_process Sys.executable_name [| "lbench"; "beside"; sock; tok |] r Unix.stdout Unix.stderr in
    Unix.close r;
    Unix.sleepf 0.5;
    let spans = ref [] in
    for r = 1 to rounds do
      fill (arg 8 205);
      let ops = List.concat (List.init ((nops + 3) / 4) (fun i -> let k = i mod n in
          let e = lines.(k) in
          if i < n then Resolve.[ Add (e, s.ps.(3), Value.Text (Printf.sprintf "r%d-%d" r i)); Retract (e, s.ps.(3), Value.Text (Printf.sprintf "r%d-%d" r i));
            Add (e, s.ps.(4), Value.Text (Printf.sprintf "k%d" r)); Add (e, s.ps.(3), Value.Text (Printf.sprintf "s%d-%d" r i)) ]
          else Resolve.[ Add (-i, s.ps.(3), Value.Text (Printf.sprintf "n%d-%d" r i)); Add (-i, s.ps.(4), Value.Text "x"); Add (-i, s.ps.(10), Value.Int i); Add (-i, s.ps.(11), Value.Text "y") ])) in
      let a = now () in
      ignore (ok (Client.write s.c s.db ops));
      let b = now () in
      Printf.printf "group of %d operations: %.0f ms\n%!" (List.length ops) (1e3 *. (b -. a));
      spans := (a, b) :: !spans;
      Unix.sleepf 1.
    done;
    let oc = Unix.out_channel_of_descr w in
    Marshal.to_channel oc !spans []; close_out oc;
    ignore (Unix.waitpid [] child)
  | "beside" ->
    (* the other process of stall: small writes until the spans of the large groups come *)
    let s = opened sock tok in
    let l = small s (fun () -> match Unix.select [ Unix.stdin ] [] [] 0. with [], _, _ -> false | _ -> true) in
    let spans : (float * float) list = Marshal.from_channel stdin in
    let i, o = List.partition (fun (t, d) -> List.exists (fun (a, b) -> t +. d > a && t < b) spans) l in
    show "small, alone " (List.map snd o);
    show "small, during" (List.map snd i)
  | "edits" ->
    let pid = Sys.argv.(4) and groups = arg 5 1000 and n = arg 6 10_000 and size = arg 7 800 in
    let s = opened sock tok in
    let pg, lines = page s n size in
    let wc = opened sock tok in
    let id = Client.watch wc.c wc.db { Query.vars = 2; where = [ { Query.e = Var 0; p = wc.ps.(0); v = Var 1 } ]; ranges = [] } in
    ignore (Client.next_push wc.c id);
    let per = min 200 (max 1 (160_000 / size)) and top = ref 0 in
    let t0 = now () in
    let say g = let r, h, a = rss pid in top := max !top r; Printf.printf "group %5d  %6.1f s  resident %d MB (anon %d), highest %d\n%!" g (now () -. t0) r a h in
    say 0;
    for g = 1 to groups do
      let at = (g * per) mod n in
      let ops = List.concat (List.init per (fun j -> let i = (at + j) mod n in let x = line i g size in
        Resolve.[ Add (lines.(i), s.ps.(5), Value.Text ("[{\"Text\":\"" ^ x ^ "\"}]")); Add (lines.(i), s.ps.(6), Value.Text x) ])) in
      ignore (ok (Client.write s.c s.db (Resolve.Add (pg, s.ps.(0), Value.Int g) :: Add (-1, s.ps.(7), Value.Link pg) :: Add (-1, s.ps.(9), Value.Int g)
        :: Add (-1, s.ps.(8), Value.Text (String.concat "" (List.init per (fun j -> line j g size)))) :: ops)));
      if g mod 50 = 0 then say g
    done
  | "page" ->
    let pid = Sys.argv.(4) and rounds = arg 5 5 and n = arg 6 10_000 and size = arg 7 800 in
    let s = opened sock tok in
    let r, w = Unix.pipe ~cloexec:true () in
    let child = Unix.create_process Sys.executable_name [| "lbench"; "beside"; sock; tok |] r Unix.stdout Unix.stderr in
    Unix.close r;
    let t0 = now () and spans = ref [] in
    let span f = let a = now () in f (); let b = now () in spans := (a, b) :: !spans; 1e3 *. (b -. a) in
    for r = 1 to rounds do
      let a = now () in
      let _, lines = page s n size in
      let filled = 1e3 *. (now () -. a) in
      let each f = List.concat_map f (Array.to_list lines) in
      let emptied = span (fun () -> ignore (ok (Client.write s.c s.db (each (fun e -> Resolve.[ Add (e, s.ps.(5), Value.Text "[]"); Add (e, s.ps.(6), Value.Text "") ]))))) in
      let erased = span (fun () -> ignore (ok (Client.write s.c s.db (each (fun e -> [ Resolve.Erase (e, "block") ]))))) in
      let res, hwm, anon = rss pid in
      Printf.printf "round %d  %6.1f s  filled %.0f ms, emptied %.0f ms, erased %.0f ms; resident %d MB (anon %d), highest %d\n%!" r (now () -. t0) filled emptied erased res anon hwm
    done;
    let oc = Unix.out_channel_of_descr w in
    Marshal.to_channel oc !spans []; close_out oc;
    ignore (Unix.waitpid [] child)
  | "load" ->
    let s = opened sock tok in
    let groups = arg 4 20 and n = arg 5 50_000 in
    let t0 = now () in
    for g = 1 to groups do
      ignore (ok (Client.write s.c s.db (List.concat (List.init (n / 2) (fun i -> Resolve.[ Add (-(i + 1), s.ps.(10), Value.Int ((g * n) + i)); Add (-(i + 1), s.ps.(11), Value.Text (Printf.sprintf "%d-%d" g i)) ])))))
    done;
    Printf.printf "%d groups of %d additions: %.2f s\n%!" groups n (now () -. t0)
  | "small" ->
    let s = opened sock tok in
    let secs = float (arg 4 5) in
    let t0 = now () in
    let l = small s (fun () -> now () -. t0 > secs) in
    show "write" (List.map snd l);
    let e = ok (Client.write s.c s.db [ Resolve.Add (-1, s.ps.(10), Value.Int 1); Add (-1, s.ps.(11), Value.Text "z") ]) in
    let e = snd (List.hd e.things) in
    let r = List.init 20_000 (fun _ -> let t = now () in ignore (ok (Client.get s.c s.db e)); now () -. t) in
    show "read " r
  | _ -> prerr_endline "stall | edits | page | load | small"
