import MojoGrimoire.Parse.Stmt
import MojoGrimoire.Print.Type

/-!
Types of the standard library that are declared by a text in the language
(#1770).

The text of a generic type names its type parameters, and itself, as a
program would. A use of the type reads the text again with each such name
standing for a type. A name that starts with one underscore is hidden: it
becomes a name that no program can write. No text has a constant test such as
`while True`, since one that makes code dead changes how the rest of the
program is checked (`MojoGrimoire.Check.programFolds`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The tokens that name the type `t`: one for a struct, also for the type
of a tuple, and otherwise those of its text. -/
def typeTokens (t : Ty) : List Tok :=
  match t with
  | .struct s => [.ident s]
  | t => ((lex (Print.tyText t)).toOption.getD []).filterMap fun k =>
      if k.tok == .newline then none else some k.tok

/-- The tokens that the token `t` of the text of a type stands for, where
`σ` gives the types that names stand for. -/
def librarySplice (σ : List (Name × Ty)) (t : Token) : List Token :=
  match t.tok with
  | .ident x => match σ.lookup x with
    | some u => (typeTokens u).map (⟨·, t.line⟩)
    | none => if x != "_" && x.startsWith "_" && !x.startsWith "__"
        then [⟨.ident ("$" ++ (x.drop 1).toString), t.line⟩] else [t]
  | _ => [t]

/-- What the text `source` declares, where `σ` gives the types that its
names stand for. -/
def libraryText (σ : List (Name × Ty)) (source : String) : Option Program :=
  let toks := ((lex source).toOption.getD []).flatMap (librarySplice σ)
  match (decls (10 * toks.length + 100) { structs := [], funs := [] }).run
      { toks, lines := [], bodies := [], library := true, imports := "Hasher" :: importedGenerics } with
  | .ok (prog, _) => some prog
  | .error _ => none

/-- The structs that the text `source` declares, where `σ` gives the types
that its names stand for. -/
def libraryStructs (σ : List (Name × Ty)) (source : String) : List StructDecl :=
  ((libraryText σ source).map (·.structs)).getD []

/-- The first struct that `source` declares, whose names stand for the types
that `σ` gives, once each of `texts` has its other text in its place. -/
def fromSource (σ : List (Name × Ty)) (texts : List (String × String)) (source : String) :
    Option StructDecl :=
  (libraryStructs σ (texts.foldl (fun s (a, b) => s.replace a b) source)).head?

/-- The struct that the first of `parts` declares, with the methods of the
other parts after its own, each static when it is in its part. -/
def joined : List StructDecl → Option StructDecl
  | [] => none
  | sd :: parts =>
    let methods := parts.flatMap fun part => part.methods.zipIdx.map fun (fd, i) => (fd, part.staticAt i)
    some (methods.foldl (init := sd) fun sd (fd, static) => { sd with
      methods := sd.methods ++ [fd]
      statics := if static then sd.statics ++ [sd.nextName fd.name] else sd.statics })

end MojoGrimoire.Parse
