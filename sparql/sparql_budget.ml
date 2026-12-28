(* What a query may take: its time and its memory, looked at while its answer is made, never once it is made.

   - The time: [work] counts what is done (a row looked at, a part of a text read) and looks at the clock each 1,024
     units, so that a loop pays an addition. Past the deadline, [Timeout]; its asker gone, [Cancelled].
   - The memory: every part of the evaluator says the bytes of what it makes before or as it makes it ([hold]), and
     gives back what its step no longer needs ([held] put back to a mark). [keep] is for what stays until the query's
     end whatever its steps drop (the names of things). Past the bound, [Past]. The bytes are those of the OCaml
     blocks, counted, not asked of the collector: the same query on the same facts is refused or answered alike
     whatever else the process does (but near the bound, where the slices of a parallel question tell).
   - What a step drops stays in the heap until the collector frees it, and the collector lets garbage grow with the
     live data: [collect] is called each time what was dropped since the last call passes half the bound. *)

exception Timeout
exception Cancelled
exception Past of string

type t = {
  most : int;  (* the bytes the query may take; max_int: no bound *)
  deadline : float;  (* Unix time past which the query stops *)
  gone : unit -> bool;  (* its asker is gone (a connection closed): the query stops *)
  mutable looks : int;
  mutable units : int;
  mutable held : int;
  mutable kept : int;
  mutable made : int;  (* every byte said to [hold] and [keep], given back or not *)
  mutable swept : int;  (* the garbage there was at the last collection: [made] less what was held *)
  mutable sweep : float;  (* the seconds the last one took *)
}

let make ?(most = max_int) ?(deadline = infinity) ?(gone = fun () -> false) () =
  { most; deadline; gone; looks = 0; units = 0; held = 0; kept = 0; made = 0; swept = 0; sweep = 0. }

(* the clock looked at now; the asker once every 64 looks *)
let check b =
  if b.deadline < infinity && Unix.gettimeofday () > b.deadline then raise Timeout;
  b.looks <- b.looks + 1;
  if b.looks land 63 = 0 && b.gone () then raise Cancelled

let work b n =
  b.units <- b.units + n;
  if b.units >= 1024 then (b.units <- 0; check b)

let bounded b = b.most < max_int

let past b = raise (Past (Printf.sprintf "the query takes more than its memory, %d bytes" b.most))

(* could [n] more bytes be made *)
let fits b n = if n > b.most - b.held - b.kept then past b

(* what the query dropped is freed, unless the time left is less than a collection takes: about 1 s for 400 MB of the
   whole process's heap at first, then what the last one took *)
let collect b =
  b.swept <- b.made - b.held - b.kept;
  let t = Unix.gettimeofday () in
  let takes = if b.sweep > 0. then b.sweep else float_of_int (Gc.quick_stat ()).heap_words *. 8. /. 4e8 in
  if t +. takes < b.deadline then begin
    Gc.full_major ();
    b.sweep <- Unix.gettimeofday () -. t
  end

let hold b n =
  fits b n;
  b.held <- b.held + n;
  b.made <- b.made + n;
  if b.made - b.held - b.kept - b.swept > b.most / 2 then collect b

let keep b n =
  fits b n;
  b.kept <- b.kept + n;
  b.made <- b.made + n

(* ---- the bytes of the blocks: a word for the header, the strings with their padding ---- *)

module S = Sparql_term

let text_bytes s = 16 + String.length s

(* a term and the [Some] around it; a literal's datatype and language are shared with the property's or the query's *)
let term_bytes = function
  | S.Thing _ -> 32
  | S.Iri s | S.Bnode s -> 32 + text_bytes s
  | S.Lit l -> 64 + text_bytes l.lex

let opt_bytes = function None -> 0 | Some t -> term_bytes t

(* a solution of [nv] variables, its terms apart: its array, and its place in two lists (made, then reversed) *)
let row_bytes nv = 8 * (nv + 7)

let sol_bytes (s : S.t option array) = Array.fold_left (fun n t -> n + opt_bytes t) (row_bytes (Array.length s)) s

(* a pair of terms in a list, made then reversed *)
let pair_bytes = 72

(* a line of a hash table: its cell, its part of the buckets while they double, and a key's own list cell *)
let entry_bytes = 80

(* a long text read by an operator (a number parsed, a message made of it): the copies it makes for a moment fit, and
   its length is work *)
let long b = function
  | S.Lit { lex; _ } when String.length lex > 512 ->
    work b (String.length lex / 64);
    fits b (4 * String.length lex)
  | _ -> ()
