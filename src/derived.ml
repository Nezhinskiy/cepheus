(* The derived facts' stamp, DIR/derived: which engine's rules gave them. A database's rules-derived facts are written
   (in its runs, and in its journal's groups), so those an engine derived wrongly stay so after an upgrade, silently.
   The file says that from group [since] on, the derived facts are those engine [engine] gives.

   An engine from before the stamp neither reads nor writes it. What it wrote is seen all the same: a clean close
   writes the group it closed at, and a database found at another group was written by an engine that knows no stamp;
   an open writes [at] = -1, and a database so stamped that was closed cleanly (its marker, Engine) was opened by such
   an engine. One case is not seen: an engine from before that opened a database this one left by dying, and died too.

   Never forced: a stamp lost or torn at a power loss is one that does not hold, and the facts are only derived once
   more. *)

type t = { engine : int; since : int; at : int  (* the group of the clean close, -1: open, or left so *) }

(* one more at each change of the engine that corrects what it derives (never at another): a database's facts are
   then derived again at its first open *)
let engine = 1

let magic = "cepheus derived\n"
let file dir = Filename.concat dir "derived"

let write (disk : Disk.t) dir s =
  let b = Buffer.create 40 in
  Buffer.add_string b magic;
  Codec.put_varint b s.engine;
  Codec.put_varint b s.since;
  Codec.put_varint b (s.at + 1);
  Buffer.add_int32_le b (Int32.of_int (Crc32c.string (Buffer.contents b)));
  let b = Buffer.to_bytes b in
  let fd = disk.openf (file dir) true in
  Fun.protect ~finally:(fun () -> disk.close fd) (fun () ->
      disk.pwrite fd 0 b 0 (Bytes.length b);
      disk.truncate fd (Bytes.length b))

let read (disk : Disk.t) dir =
  if not (disk.exists (file dir)) then None
  else
    match Disk.read_all disk (file dir) with
    | exception Disk.Io _ -> None
    | b ->
      let n = Bytes.length b - 4 and m = String.length magic in
      if n < m || Bytes.sub_string b 0 m <> magic || Int32.to_int (Bytes.get_int32_le b n) land 0xFFFFFFFF <> Crc32c.bytes b 0 n then None
      else
        let r = { Codec.buf = b; pos = m; stop = n } in
        match
          let engine = Codec.get_varint r in
          let since = Codec.get_varint r in
          let at = Codec.get_varint r - 1 in
          { engine; since; at }
        with
        | s -> Some s
        | exception Codec.Short -> None

(* the group from which the database's derived facts are this engine's, 0 if nothing says so: the database at [group],
   [clean] when it was closed cleanly *)
let sound s ~clean ~group =
  match s with
  | Some s when s.engine = engine && s.since > 0 && s.since <= group && (if s.at < 0 then not clean else s.at = group) -> s.since
  | _ -> 0

(* a copy of [src]'s files in [dst], cut after [group], [clean] when [src] is closed cleanly: its stamp, when what it
   holds is this engine's; a copy without one has its facts derived again once it is opened *)
let copy disk src dst ~clean ~group =
  match read disk src with
  | Some s when s.engine = engine && s.since > 0 && s.since <= group && (if s.at < 0 then not clean else group <= s.at) ->
    write Disk.real dst { s with at = group }
  | _ -> ()
