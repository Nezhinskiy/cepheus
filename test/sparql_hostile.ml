(* Questions made to exhaust the one who answers them: each is run with a bound on its memory and a time, over FACTS
   facts in this process (10,000 by default; 150,000 is an app's), and the process may grow by little more than the
   bound, and take little more than the time, whatever the question answers. Linux tells the most a process held
   (VmHWM, put back by clear_refs); elsewhere the answers alone are checked.

     sparql_hostile.exe [-v] [NAME...]     FACTS=150000 MEMORY=200000000 SECONDS=5 *)

open Cepheus
module R = Cepheus_rdf
module Q = Cepheus_sparql.Sparql_query
module U = Cepheus_sparql.Sparql_update

let env name d = match Sys.getenv_opt name with Some s -> int_of_string s | None -> d
let facts = env "FACTS" 10_000
let memory = env "MEMORY" 40_000_000
let seconds = match Sys.getenv_opt "SECONDS" with Some s -> float_of_string s | None -> 0.25
let args = List.tl (Array.to_list Sys.argv)
let verbose = List.mem "-v" args
let only = List.filter (fun a -> a <> "-v") args

let failures = ref 0
let checks = ref 0
let check name ok = incr checks; if not ok then (incr failures; Printf.printf "FAIL %s\n%!" name)

(* things of five facts: a chain, a group, a name, a number, a class; and one long text *)
let db =
  let db = fork empty in
  ignore (Result.get_ok (R.setup db));
  let things = facts / 5 in
  let write b = match U.run (R.backend db) ("INSERT DATA {" ^ Buffer.contents b ^ " }") with Ok _ -> Buffer.clear b | Error e -> failwith (U.error_message e) in
  let b = Buffer.create (1 lsl 20) in
  for i = 1 to things do
    Printf.bprintf b " <http://a/t%d> <http://a/next> <http://a/t%d> ; <http://a/in> <http://a/g%d> ; <http://a/name> \"nom %d aaaaaaaaaaaaaaaaaaaaaaaa\" ; <http://a/v> %d ; a <http://a/T> ." i (i + 1)
      (i mod 7) i i;
    if i mod 2000 = 0 || i = things then write b
  done;
  Printf.bprintf b " <http://a/long> <http://a/text> \"%s\"" (String.make 100_000 'a');
  write b;
  db

let v = view db

let status key =
  match open_in "/proc/self/status" with
  | exception Sys_error _ -> 0
  | ic ->
    let rec go () = match input_line ic with l when String.starts_with ~prefix:key l -> Scanf.sscanf (String.sub l (String.length key) (String.length l - String.length key)) ": %d" Fun.id | _ -> go () | exception End_of_file -> 0 in
    Fun.protect ~finally:(fun () -> close_in ic) go

let from_here () = try let oc = open_out "/proc/self/clear_refs" in output_string oc "5"; close_out oc with Sys_error _ -> ()

let times n s = String.concat "" (List.init n (fun _ -> s))
let list n sep f = String.concat sep (List.init n f)

(* a text doubled n times by one BIND a time, from ?s0 *)
let doubled n f = list n " " (fun i -> Printf.sprintf "BIND(%s AS ?s%d)" (f (Printf.sprintf "?s%d" i)) (i + 1))

let name = "?a <http://a/name> ?n . ?b <http://a/name> ?m"
let all = "?a <http://a/name> ?n"
let long = "<http://a/long> <http://a/text> ?s0"

(* (name, question, its answer must be a refusal) *)
let questions =
  [ "distinct of a product", "SELECT DISTINCT ?n ?m WHERE { " ^ name ^ " }", true;
    "product of three counted", "SELECT (COUNT(*) AS ?n) WHERE { ?a <http://a/v> ?b . ?c <http://a/v> ?d . ?e <http://a/v> ?f }", true;
    "an equijoin sorted", "SELECT ?a ?b WHERE { ?a <http://a/in> ?g . ?b <http://a/in> ?g } ORDER BY ?a ?b", true;
    "a hash join of two groups", "SELECT * WHERE { { SELECT ?a ?g WHERE { ?a <http://a/in> ?g } } { SELECT ?b ?g WHERE { ?b <http://a/in> ?g } } }", true;
    "a left join of everything", "SELECT * WHERE { ?a <http://a/in> ?g OPTIONAL { { ?b <http://a/in> ?g } UNION { ?b <http://a/v> ?w } } }", true;
    "a minus of two sets that share nothing alike", "SELECT * WHERE { ?a <http://a/v> ?b MINUS { ?a <http://a/v> ?c OPTIONAL { ?c <http://a/none> ?b } FILTER(?c < 0 || ?c != ?c + 1) ?z <http://a/v> ?c } }", false;
    "a union of unions", "SELECT * WHERE { " ^ list 64 " UNION " (fun _ -> "{ ?a ?p ?b }") ^ " }", true;
    "concat of concats grouped", "SELECT (GROUP_CONCAT(?n) AS ?s) WHERE { " ^ all ^ " . ?b <http://a/in> <http://a/g1> }", true;
    "one group concat a group", "SELECT ?g (GROUP_CONCAT(CONCAT(?n, ?n, ?n, ?n, ?n, ?n)) AS ?s) (GROUP_CONCAT(DISTINCT ?n) AS ?t) WHERE { ?a <http://a/in> ?g . ?b <http://a/in> ?g . ?b <http://a/name> ?n } GROUP BY ?g", true;
    "a text doubled 40 times", "SELECT (STRLEN(?s40) AS ?n) WHERE { " ^ long ^ " " ^ doubled 40 (fun x -> Printf.sprintf "CONCAT(%s, %s)" x x) ^ " }", true;
    "a text replaced by itself", "SELECT (STRLEN(?s8) AS ?n) WHERE { " ^ long ^ " " ^ doubled 8 (fun x -> Printf.sprintf "REPLACE(%s, \"a\", \"aaaaaaaaaaaaaaaa\")" x) ^ " }", true;
    "a long text in each row", "SELECT ?n (CONCAT(?s0, ?n) AS ?t) WHERE { " ^ long ^ " . " ^ all ^ " }", true;
    "a filter on long texts made in each row", "SELECT ?n WHERE { " ^ long ^ " . " ^ all ^ " FILTER(CONTAINS(UCASE(CONCAT(?s0, ?n)), \"B\")) }", false;
    "a regex of nested repeats", "SELECT ?n WHERE { " ^ long ^ " . " ^ all ^ " FILTER(REGEX(CONCAT(?s0, ?n), \"^(((a+)+)+)+b$\")) }", false;
    "a regex of thousands of groups", "SELECT ?n WHERE { " ^ long ^ " FILTER(REGEX(?s0, \"" ^ times 2000 "(a?)" ^ "b\")) }", false;
    "a regex of an empty body", "ASK { FILTER(REGEX(\"a\", \"((?:(?:(?:){100000}){100000}){100000}){100000}\")) }", false;
    "a replace with thousands of groups", "SELECT (STRLEN(REPLACE(?s0, \"" ^ times 2000 "(a?)" ^ "b\", \"$1\")) AS ?n) WHERE { " ^ long ^ " }", false;
    "a long needle in a long text", "SELECT ?n WHERE { " ^ long ^ " . " ^ all ^ " FILTER(CONTAINS(?s0, CONCAT(SUBSTR(?s0, 1, 50000), \"b\", ?n))) }", false;
    "a digest of long texts", "SELECT (MAX(SHA512(CONCAT(?s0, ?n))) AS ?h) WHERE { " ^ long ^ " . " ^ all ^ " }", false;
    "IRIs made without end", "SELECT (COUNT(DISTINCT IRI(CONCAT(\"http://b/\", ?s0, ?n))) AS ?c) WHERE { " ^ long ^ " . " ^ all ^ " }", true;
    "a closure between all", "SELECT ?a ?b WHERE { ?a (<http://a/next>|^<http://a/next>)+ ?b }", true;
    "a closure counted", "SELECT (COUNT(*) AS ?n) WHERE { ?a (<http://a/next>/<http://a/next>?)* ?b }", true;
    "a path through its groups", "SELECT ?a ?b WHERE { ?a <http://a/in>/^<http://a/in>/<http://a/in>/^<http://a/in> ?b }", true;
    "an exists a row", "SELECT ?a WHERE { ?a <http://a/v> ?x FILTER NOT EXISTS { ?b <http://a/v> ?y . ?c <http://a/in> <http://a/g1> FILTER(?x + ?y < 0) } }", false;
    "sub-selects nested", "SELECT * WHERE { { SELECT DISTINCT ?n ?m WHERE { { SELECT * WHERE { " ^ name ^ " } ORDER BY ?m } } } }", true;
    "a product by variable predicates", "SELECT * WHERE { ?a ?p ?b . ?c ?q ?d }", true;
    "values by values", (let t v = "VALUES ?" ^ v ^ " { " ^ list 2000 " " string_of_int ^ " }" in "SELECT * WHERE { " ^ t "x" ^ t "y" ^ t "z" ^ " }"), true;
    "a thousand columns", "SELECT " ^ list 1000 " " (fun i -> Printf.sprintf "(CONCAT(?n, \"%d\") AS ?c%d)" i i) ^ " WHERE { " ^ all ^ " }", true;
    "a list of 20,000 values in each row", "SELECT ?x WHERE { ?a <http://a/v> ?x FILTER(?x + 0.5 IN (" ^ list 20_000 ", " string_of_int ^ ")) }", false;
    "a sum of 200,000 terms in each row", "SELECT ?x WHERE { ?a <http://a/v> ?x FILTER(" ^ list 200_000 " +" (fun _ -> "?x") ^ " < 0) }", true;
    "a graph built by thousands a row", "CONSTRUCT { " ^ list 200 " . " (fun i -> Printf.sprintf "?a <http://a/c%d> ?n" i) ^ " } WHERE { " ^ all ^ " }", true;
    "a description of everything", "DESCRIBE ?a ?b WHERE { " ^ name ^ " }", true;
    "blank nodes by the thousand", "SELECT ?n WHERE { " ^ all ^ " . ?b <http://a/v> ?w FILTER(isIRI(BNODE(CONCAT(?n, STR(?w))))) }", true;
    "patterns by the thousand", "SELECT (COUNT(*) AS ?n) WHERE { " ^ list 3000 " . " (fun i -> Printf.sprintf "?a%d <http://a/next> ?a%d" i (i + 1)) ^ " }", false;
    "patterns that share nothing", "SELECT * WHERE { " ^ list 3000 " . " (fun i -> Printf.sprintf "?a%d <http://a/v> ?b%d" i i) ^ " }", true;
    "binds by the thousand", "SELECT * WHERE { " ^ all ^ " " ^ list 25_000 " " (fun i -> Printf.sprintf "BIND(?n AS ?x%d)" i) ^ " }", true;
    "values one after the other", "SELECT * WHERE { " ^ list 80_000 "" (fun _ -> "VALUES?x{1}") ^ " }", false;
    "unions by the thousand", "SELECT (COUNT(*) AS ?n) WHERE { " ^ list 20_000 " UNION " (fun _ -> "{ ?a a ?b }") ^ " }", false;
    "optionals by the thousand", "SELECT * WHERE { ?a <http://a/v> 1 " ^ list 20_000 " " (fun i -> Printf.sprintf "OPTIONAL { ?a <http://a/v> ?x%d }" i) ^ " }", false;
    "a path of alternatives", "SELECT (COUNT(*) AS ?n) WHERE { ?a (" ^ list 300 "|" (fun i -> Printf.sprintf "<http://a/%s>" (if i land 1 = 0 then "v" else "in")) ^ ")+ ?b }", false;
    "a sort of long texts alike", "SELECT ?t WHERE { " ^ long ^ " . " ^ all ^ " BIND(CONCAT(SUBSTR(?s0, 1, 2000), ?n) AS ?t) } ORDER BY ?t DESC(?t) LCASE(?t)", false;
    "a group a row", "SELECT ?k (COUNT(*) AS ?c) (SAMPLE(?m) AS ?s) WHERE { ?a <http://a/name> ?n ; <http://a/v> ?w . ?b <http://a/v> ?m FILTER(?m < 50) } GROUP BY (CONCAT(?n, STR(?m), STR(?w)) AS ?k) HAVING(COUNT(*) > 0)", true;
    "numbers of thousands of digits", "SELECT (SUM(<http://www.w3.org/2001/XMLSchema#decimal>(CONCAT(REPLACE(?s0, \"a\", \"0000000000\"), STR(?w)))) AS ?s) WHERE { " ^ long ^ " . ?a <http://a/v> ?w }", false;
    "a pattern made for each row", "SELECT ?n WHERE { " ^ long ^ " . " ^ all ^ " FILTER(REGEX(?n, CONCAT(\"(a{9000})+\", ?n, SUBSTR(?s0, 1, 9000)))) }", false;
    "a class of thousands of characters", "SELECT ?n WHERE { " ^ long ^ " FILTER(REGEX(?s0, \"[" ^ times 60_000 "b" ^ "]+$\")) }", false;
    "IRIs of a thousand dots", "SELECT (IRI(REPLACE(?s0, \"a\", \"/..//\")) AS ?i) WHERE { " ^ long ^ " } ", false;
    "every graph", "SELECT * WHERE { GRAPH ?g { ?a ?p ?b } ?c ?q ?d }", false;
    "a filter of ors", "SELECT * WHERE { ?a <http://a/v> ?x FILTER(" ^ list 200_000 "||" (fun _ -> "?z") ^ ") }", true;
    "minus a set each row", "SELECT * WHERE { ?a <http://a/v> ?x MINUS { ?b <http://a/v> ?y MINUS { ?b <http://a/v> ?z . ?c <http://a/in> <http://a/none> } } MINUS { ?q <http://a/v> ?y OPTIONAL { ?q <http://a/none> ?x } } }", false;
    "long texts encoded", "SELECT (ENCODE_FOR_URI(ENCODE_FOR_URI(ENCODE_FOR_URI(REPLACE(?s0, \"a\", \"          \")))) AS ?t) WHERE { " ^ long ^ " . " ^ all ^ " }", true ]

let () =
  let run ~memory ~seconds text = Q.run ~opts:{ Q.default_options with memory = Some memory; timeout = Some seconds } v text in
  List.iter
    (fun (name, text, refused) ->
      if only = [] || List.exists (fun o -> Cepheus_rdf.Rdf_util.find_sub name o <> None) only then begin
        Gc.compact ();
        from_here ();
        let base = status "VmRSS" in
        let t = Unix.gettimeofday () in
        let r = run ~memory ~seconds text in
        let t = Unix.gettimeofday () -. t in
        let grown = (status "VmHWM" - base) / 1024 in
        let said = match r with Ok (Q.Rows r) -> Printf.sprintf "%d rows" (List.length r.rows) | Ok (Q.Bool b) -> string_of_bool b | Ok (Q.Graph l) -> Printf.sprintf "%d triples" (List.length l) | Error e -> Q.error_message e in
        if verbose then Printf.printf "%-46s %6.2f s %5d MB  %s\n%!" name t grown said;
        check (Printf.sprintf "%s: in its time (%.2f s)" name t) (t < seconds +. 0.5);
        check (Printf.sprintf "%s: within its memory (%d MB more)" name grown) (grown < (memory / 1_000_000 * 5 / 4) + 24);
        check (Printf.sprintf "%s: refused, not answered (%s)" name said) ((not refused) || match r with Error (Q.Limit _ | Q.Timeout) -> true | _ -> false)
      end)
    questions;
  (* a bound changes no answer that is within it, and what a step gives back is counted right: the same rows, in the same
     order, from a bound that the whole of the steps made, added up, would pass many times *)
  let ordinary =
    [ "SELECT ?x ?n WHERE { ?x <http://a/v> ?v ; <http://a/name> ?n FILTER(?v < 500) } ORDER BY DESC(?n) LIMIT 100 OFFSET 7";
      "SELECT ?g (COUNT(*) AS ?c) (SUM(?v) AS ?s) (GROUP_CONCAT(?n) AS ?t) WHERE { ?x <http://a/in> ?g ; <http://a/v> ?v ; <http://a/name> ?n } GROUP BY ?g HAVING(SUM(?v) > 0)";
      "SELECT * WHERE { { SELECT ?a ?v WHERE { ?a <http://a/v> ?v } } { SELECT ?a ?n WHERE { ?a <http://a/name> ?n } } }";
      "SELECT * WHERE { ?a <http://a/v> ?v OPTIONAL { ?a <http://a/none> ?z } OPTIONAL { { ?a <http://a/next> ?b } UNION { ?a <http://a/in> ?b } } }";
      "SELECT DISTINCT ?p WHERE { ?a ?p ?b MINUS { ?a <http://a/in> <http://a/g1> } }";
      "SELECT ?x WHERE { ?x <http://a/in> <http://a/g2> FILTER EXISTS { ?x <http://a/next>/<http://a/next> ?y . ?y <http://a/v> ?v FILTER(?v < 90) } }";
      "SELECT ?b WHERE { <http://a/t3> (<http://a/next>|<http://a/none>)+ ?b . ?b <http://a/v> ?v FILTER(?v < 60) }";
      "SELECT (STRLEN(?t) AS ?l) WHERE { ?x <http://a/v> ?v ; <http://a/name> ?n BIND(UCASE(REPLACE(CONCAT(?n, ?n), \"nom ([0-9]+)\", \"$1$1\")) AS ?t) FILTER(REGEX(?t, \"A[0-9]+7\")) }";
      "CONSTRUCT { ?x <http://a/t> ?n } WHERE { ?x <http://a/name> ?n }" ]
  in
  if only = [] then
    List.iter
      (fun q ->
        let free = Q.run v q and bounded = run ~memory ~seconds:30. q in
        check ("the same answer with a bound and without: " ^ q) (free = bounded && match free with Ok (Q.Rows { rows = []; _ } | Q.Graph []) | Error _ -> false | _ -> true))
      ordinary;
  if !failures > 0 then (Printf.printf "sparql hostile: %d of %d checks failed\n" !failures !checks; exit 1)
  else Printf.printf "sparql hostile: %d checks, 0 failures\n" !checks
