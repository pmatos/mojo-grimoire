import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Parse.HeldStructs
import MojoGrimoire.Parse.Stmt
import MojoGrimoire.Print.Type

/-!
Types of the standard library that are declared by a text in the language
(#1770).

The text of a generic type names its type parameters, and itself, as a
program would. A use of the type reads the text again with each such name
standing for a type. A name that starts with one underscore is hidden: it
becomes a name that no program can write.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The tokens that name the type `t`: one for a struct, also for the type
of a tuple, on its own or in a list or an array, and otherwise those of its
text. -/
def typeTokens (t : Ty) : List Tok :=
  match t with
  | .struct s => [.ident s]
  | .noneType => [.ident Check.noneKey]
  | .list u => [.ident "List", .sym "["] ++ typeTokens u ++ [.sym "]"]
  | .array u n => [.ident "Array", .sym "["] ++ typeTokens u ++ [.sym ",", .int n, .sym "]"]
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

/-- Whether `t` is the type of `None`, or of a list or an array of it. -/
def elemOfNone : Ty → Bool
  | .noneType => true
  | .list t | .array t _ => elemOfNone t
  | _ => false

/-- What the text `source` declares, where `σ` gives the types that its
names stand for. -/
def libraryText (σ : List (Name × Ty)) (source : String) : Option Program :=
  let toks := ((lex source).toOption.getD []).flatMap (librarySplice σ)
  match (decls (10 * toks.length + 100) { structs := [], funs := [] }).run
      { toks, lines := [], bodies := [], library := true, imports := "Hasher" :: importedGenerics
        heldStructs := heldStructsIn (toks.map (·.tok)) } with
  | .ok (prog, _) => some (if σ.any fun (_, t) => elemOfNone t then bindBuiltinNames prog else prog)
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

/-- The call that stands for a value of the type `t` that a variant would have
to hold as one of a type that it does not have (#2059). It fails only when its
function is instantiated. -/
def otherType (t : Ty) : Expr := .call (functionName "otherType" [Print.tyText t]) []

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
