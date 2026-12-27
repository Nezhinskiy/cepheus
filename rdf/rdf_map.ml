(* RDF in Cepheus: what a triple becomes, and back.

   - An IRI, or a blank node a document names, is a thing with the fact [t rdf/iri "IRI"] (unique: the table IRI <->
     thing, kept in the database); a named blank node's text is "_:" ^ scope ^ ":" ^ label, the scope naming the load
     (no IRI starts with "_:", a scheme starting with a letter). An anonymous blank node is a thing with no name.
   - A predicate is one property a kind of object it takes: "rdf/P" for IRIs and blank nodes (a link), "rdf/P @tag"
     for its texts in a language (the tag in lower case, as RDF 1.1's value space holds it; a thing's text in one
     language is one lookup), "rdf/P ^^D" for a literal of datatype D (a decimal of at most 6 digits after its point in
     one property, Money of 6 digits), "rdf/P ^^D SHAPE" when its value needs a shape (a date's zone as written, "lex"
     for a literal Cepheus holds as its text), and " graph G" after any of them for a named graph's triples. IRIs and
     tags hold no space, so a name parses back. The OWL vocabulary's link predicates of the default graph are the OWL
     library's own properties (rdf:type is owl/Type).
   - Each property of the default graph has a member thing m, the OWL library's description of it:
     [m rdf/predicate t_P] [m rdf/kind "<the name's suffix>"] [m owl/Property p]. The rules [rules] give the members
     the axioms written about P, kind by kind.
   - A literal is a value of its datatype exactly (an integer an Int, a decimal Money of 6 digits, a double a Float,
     a date a Date of its zone), else its lexical form as a Text (the shape "lex"): no literal is lost; a lexical form
     that is not canonical comes back canonical ("01" as "1", "12.50" as "12.5"), its value the same. *)

include Rdf_kinds

let backend db =
  { view = (fun () -> Cepheus.view db); write = (fun ~why ops -> Cepheus.write db ~why ops); declare = Cepheus.declare db;
    define = (fun rs -> Result.map ignore (Cepheus.define db rs)) }

let setup db = setup_via (backend db)

(* the rules that give the members what is written about their predicates (rdf/base/rdf_rules.ml) *)
let rules = Rdf_rules.rules
