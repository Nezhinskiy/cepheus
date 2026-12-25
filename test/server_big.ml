(* A request, or an answer, that passes the frame's limit (16 MiB), and a server that ends the connection each time it is
   asked something: never a loop.
   - The library refuses such a request itself, too_large, with its size and the limit, whatever it is (a write, a
     question, a watch), and its connection goes on.
   - The server refuses it too, to a program that sends it all the same (a library of before): the request's own
     answer, too_large, its bytes read and dropped, never held, and the connection goes on; before a token is shown, or past
     1 GiB, it closes.
   - Behind a door that cuts the connection at each write, or answers what is no frame, a request ends unreachable once the
     retry budget is spent, tried a few times, not thousands.

     server_big.exe DIR
     server_big.exe door SOCKET OTHER   (test/cesia.sh: the door alone, OTHER.cuts its count) *)

open Cepheus
open Cepheus_server
module C = Check

let bin = Filename.concat (Filename.dirname (Filename.dirname Sys.executable_name)) "bin/main.exe"

let run args = Sys.command (String.concat " " (List.map Filename.quote (bin :: args)) ^ " > /dev/null")

let contains s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let write_all fd b n = Fdpass.write_all fd b 0 n

let unix_conn sock =
  let fd = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  Unix.connect fd (Unix.ADDR_UNIX sock);
  fd

(* exactly [n] bytes, or End_of_file *)
let really fd n =
  let b = Bytes.create n in
  let rec go o = if o < n then match Unix.read fd b o (n - o) with 0 -> raise End_of_file | k -> go (o + k) in
  go 0;
  b

(* the next frame, whole *)
let frame fd =
  let h = really fd 4 in
  Bytes.cat h (really fd (Wire.u32 h 0))

let kind f = Bytes.get_uint8 f 8

let reply f = Wire.get_reply (kind f) (Bytes.get_uint8 f 9) (Codec.reader f Wire.header (Bytes.length f - Wire.header))

(* what a door does of a request: pass it, cut the connection, or answer it with what is no frame *)
type act = Pass | Cut | Garble

(* A door before the server at [sock]: the connections made to [other] go to it, but for the requests [act] stops. *)
let door sock other act stopped =
  (try Sys.remove other with Sys_error _ -> ());
  let l = Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  Unix.bind l (Unix.ADDR_UNIX other);
  Unix.listen l 16;
  let one fd =
    let to_ = unix_conn sock in
    let shut () = List.iter (fun s -> try Unix.shutdown s Unix.SHUTDOWN_ALL with Unix.Unix_error _ -> ()) [ fd; to_ ] in
    let back =
      Thread.create
        (fun () ->
          let b = Bytes.create 65536 in
          try
            let rec go () = match Unix.read to_ b 0 65536 with 0 -> () | k -> write_all fd b k; go () in
            go ()
          with Unix.Unix_error _ -> ())
        ()
    in
    (try
       let rec go () =
         let f = frame fd in
         match act (kind f) with
         | Pass -> write_all to_ f (Bytes.length f); go ()
         | Cut -> stopped ()
         | Garble -> stopped (); write_all fd (Bytes.make 64 '\255') 64
       in
       go ()
     with End_of_file | Unix.Unix_error _ -> ());
    shut ();
    Thread.join back;
    Unix.close fd;
    Unix.close to_
  in
  ignore (Thread.create (fun () -> while true do let fd, _ = Unix.accept ~cloexec:true l in ignore (Thread.create one fd) done) ())

let timed f = let t = Unix.gettimeofday () in let r = f () in r, Unix.gettimeofday () -. t

let too_big what (r, s) =
  C.check
    (match r with Error (e : Client.error) -> e.code = "too_large" && contains e.message "16777216" | Ok _ -> false)
    "%s: too_large, with the limit (%s)" what (match r with Error e -> e.code ^ ": " ^ e.message | Ok _ -> "Ok");
  C.check (s < 5.) "%s: refused at once (%.2f s)" what s

let tests dir =
  C.rmrf dir;
  Unix.mkdir dir 0o700;
  let a = Filename.concat dir "a" in
  C.check (run [ "cluster"; "init"; "big"; "--dir"; a ] = 0) "cluster init";
  let cfg = Filename.concat a "cluster.toml" in
  let port = 20000 + ((Unix.getpid () + 11) mod 20000) in
  let s = In_channel.with_open_bin cfg In_channel.input_all in
  let s = String.split_on_char '\n' s |> List.map (fun l -> if contains l "127.0.0.1:7400" then Printf.sprintf "listen = \"127.0.0.1:%d\"" port else l) |> String.concat "\n" in
  Out_channel.with_open_bin cfg (fun oc -> output_string oc s);
  let token = Filename.concat a "app.token" in
  C.check (Sys.command (Printf.sprintf "%s token add app --database main=write --config %s > %s" bin (Filename.quote cfg) (Filename.quote token)) = 0) "token add";
  let tok = String.trim (In_channel.with_open_bin token In_channel.input_all) in
  let sock = Filename.concat a (Printf.sprintf "run/.s.cepheus.%d" port) in
  let pid = Serve.start bin cfg in
  let t0 = Unix.gettimeofday () in
  while not (Sys.file_exists sock) && Unix.gettimeofday () -. t0 < 30. do Thread.delay 0.01 done;
  let conn sock = match Client.connect (Client.Unix_socket sock) tok with Ok c -> c | Error m -> failwith m in
  let c = conn sock in
  let prop name typ = { Schema.name; typ; many = false; unique = false } in
  let db, pt = match Client.declare c "main" [ prop "note/text" Value.Ttext ] with Ok (db, [ p ]) -> db, p | _ -> failwith "declare" in
  let mib = 1 lsl 20 in
  let notes n = List.init n (fun k -> Resolve.Add (-(k + 1), pt, Value.Text (String.make mib (Char.chr (97 + (k mod 26)))))) in
  let small c db = match Client.write c db [ Resolve.Add (-1, pt, Value.Text "small") ] with Ok _ -> true | Error _ -> false in
  (* ---- the library *)
  let fd = c.Client.fd in
  too_big "a write of 17 MiB" (timed (fun () -> Client.write c db (notes 17)));
  C.check (c.Client.fd == fd && small c db) "then the same connection writes";
  C.check (match Client.write c db (notes 15) with Ok _ -> true | Error _ -> false) "a write of 15 MiB passes";
  let q ranges = { Query.vars = 2; where = [ { Query.e = Var 0; p = pt; v = Var 1 } ]; ranges } in
  let wide = [ Question.In (1, List.init 17 (fun k -> Value.Text (String.make mib (Char.chr (97 + k))))) ] in
  let far = Client.open_db ~local:false c "main" in
  let far = match far with Ok d -> d | Error e -> failwith e.message in
  too_big "a question of 17 MiB" (timed (fun () -> Client.find c far ~extra:wide (q [])));
  C.check (c.Client.fd == fd && small c db) "then the same connection writes";
  (* ---- the server, asked by a program that doesn't look *)
  let raw = unix_conn sock in
  let send id req =
    let body = Buffer.create 64 and f = Buffer.create 64 in
    Wire.put_request body req;
    Wire.add_frame f ~id ~kind:(Wire.request_kind req) ~flags:0 body;
    write_all raw (Buffer.to_bytes f) (Buffer.length f)
  in
  let hello = Wire.Hello { version = Wire.version; token = tok; program = "raw"; session = 0 } in
  let header len id kind =
    let b = Bytes.make Wire.header '\000' in
    Bytes.set_int32_le b 0 (Int32.of_int len);
    Bytes.set_int32_le b 4 (Int32.of_int id);
    Bytes.set_uint8 b 8 kind;
    b
  in
  Unix.setsockopt_float raw Unix.SO_RCVTIMEO 20.;
  send 1 hello;
  ignore (frame raw);
  let huge = 40 * mib in
  (* the header in two halves: its first bytes alone don't tell which request it is *)
  let h = header (huge + 6) 77 Wire.k_write in
  let chunk = Bytes.make mib 'x' in
  (match
     write_all raw h 6;
     Thread.delay 0.05;
     write_all raw (Bytes.sub h 6 4) 4;
     for _ = 1 to 40 do write_all raw chunk mib done;
     send 78 (Wire.Ping "after");
     let one = frame raw in
     let two = frame raw in
     one, two
   with
   | one, two ->
     C.check
       (Wire.u32 one 4 = 77 && match reply one with Wire.Err e -> e.code = "too_large" && contains e.message "16777216" && contains e.message (string_of_int (huge + 6)) | _ -> false)
       "the server answers that request itself: too_large, its size and the limit";
     C.check (Wire.u32 two 4 = 78 && reply two = Wire.Pong "after") "and the connection goes on"
   | exception (End_of_file | Unix.Unix_error _) -> C.check false "the server closed the connection on a request of 40 MiB");
  (try Unix.close raw with Unix.Unix_error _ -> ());
  let closes what bytes =
    let fd = unix_conn sock in
    Unix.setsockopt_float fd Unix.SO_RCVTIMEO 5.;
    List.iter (fun b -> write_all fd b (Bytes.length b)) bytes;
    let rec last f = match frame fd with f -> last (Some f) | exception (End_of_file | Unix.Unix_error (Unix.ECONNRESET, _, _)) -> f, true | exception Unix.Unix_error _ -> f, false in
    let f, closed = last None in
    C.check (closed && match f with Some f -> (match reply f with Wire.Err e -> e.code = "too_large" | _ -> false) | None -> false) "%s: too_large, closed" what;
    Unix.close fd
  in
  let framed req = let body = Buffer.create 64 and f = Buffer.create 64 in Wire.put_request body req; Wire.add_frame f ~id:1 ~kind:(Wire.request_kind req) ~flags:0 body; Buffer.to_bytes f in
  closes "17 MiB before a token is shown" [ header (17 * mib) 5 Wire.k_write ];
  closes "a length past 1 GiB" [ framed hello; header ((1 lsl 30) + 1) 5 Wire.k_write ];
  (* ---- a door that cuts at each write, or garbles each question *)
  let behind name act =
    let other = Filename.concat a name and n = Atomic.make 0 in
    door sock other act (fun () -> Atomic.incr n);
    conn other, n
  in
  Client.retry_budget := 2.0;
  let bounded what n (r, s) =
    C.check (match r with Error (e : Client.error) -> e.code = "unreachable" | Ok _ -> false) "%s: unreachable" what;
    C.check (s > 1. && s < 6.) "%s: within the retry budget of 2 s (%.1f s)" what s;
    C.check (Atomic.get n >= 2 && Atomic.get n < 20) "%s: tried a few times (%d)" what (Atomic.get n)
  in
  let cut = fun k -> if k = Wire.k_write then Cut else Pass in
  let c1, n1 = behind "cut" cut in
  let d1 = match Client.open_db ~local:false c1 "main" with Ok d -> d | Error e -> failwith e.message in
  bounded "a write cut each time" n1 (timed (fun () -> Client.write c1 d1 [ Resolve.Add (-1, pt, Value.Text "cut") ]));
  C.check (match Client.find c1 d1 (q []) with Ok _ -> true | Error _ -> false) "then the connection reads";
  Client.close c1;
  let c2, n2 = behind "seek" cut in
  c2.Client.seek_writes <- true;
  let d2 = match Client.open_db ~local:false c2 "main" with Ok d -> d | Error e -> failwith e.message in
  bounded "the same, following the server that takes writes" n2 (timed (fun () -> Client.write c2 d2 [ Resolve.Add (-1, pt, Value.Text "cut") ]));
  Client.close c2;
  let c3, n3 = behind "garble" (fun k -> if k = Wire.k_find then Garble else Pass) in
  let d3 = match Client.open_db ~local:false c3 "main" with Ok d -> d | Error e -> failwith e.message in
  bounded "an answer that is no frame" n3
    (timed (fun () -> match Client.find c3 d3 (q []) with r -> r | exception Client.Broken m -> Error { Client.code = "unreachable"; message = m }));
  Client.close c3;
  Client.close c;
  Unix.kill pid Sys.sigterm;
  (match Serve.wait pid with _, Unix.WEXITED 0 -> C.check true "a clean stop" | _ -> C.check false "not a clean stop");
  (try Sys.remove (Follow.page_of_dir (Filename.concat a "data/main")) with Sys_error _ -> ());
  C.rmrf dir;
  C.finish "requests too big"

let () =
  match Sys.argv with
  | [| _; "door"; sock; other |] ->
    let n = Atomic.make 0 in
    door sock other
      (fun k -> if k = Wire.k_write then Cut else Pass)
      (fun () ->
        Atomic.incr n;
        Out_channel.with_open_bin (other ^ ".cuts") (fun oc -> output_string oc (string_of_int (Atomic.get n))));
    while true do Thread.delay 3600. done
  | [| _; d |] -> tests d
  | _ -> prerr_endline "server_big.exe DIR"; exit 2
