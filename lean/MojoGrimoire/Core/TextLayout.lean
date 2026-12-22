import MojoGrimoire.Core.Syntax

/-!
The keywords of `print` and of `String` (#1740): `sep`, the text between
two values, and `end`, the text after the last one.

The two keywords are evaluated in the order of the text with the values, so
a program holds them among the arguments, in that order. A first argument
that no source can write, the layout, says which of the others they are.
-/

namespace MojoGrimoire.Core

/-- Which of the arguments of a `print` or a `String` are its `sep` and its
`end`, by their places in the text. -/
structure TextLayout where
  sep : Option Nat := none
  stop : Option Nat := none
  deriving BEq, Repr

/-- The start of the name that a layout is written as. -/
def layoutPrefix : String := "$layout "

/-- The first argument that gives the layout `l`. -/
def TextLayout.mark (l : TextLayout) : Expr :=
  let place (i : Option Nat) := i.elim "-" toString
  .funRef (layoutPrefix ++ place l.sep ++ " " ++ place l.stop)

/-- Whether `f` is the name that a layout is written as. -/
def isLayout (f : Name) : Bool := f.startsWith layoutPrefix

/-- The arguments `args` of a `print` or a `String` without their layout,
and the layout, if they have one. -/
def splitLayout (args : List Expr) : Option TextLayout × List Expr :=
  match args with
  | .funRef f :: rest => if !isLayout f then (none, args) else
    match (f.drop layoutPrefix.length).toString.splitOn " " with
    | [a, b] => (some ⟨a.toNat?, b.toNat?⟩, rest)
    | _ => (none, args)
  | _ => (none, args)

/-- The text that the arguments write, where `parts` gives what each one
writes and `l` which are `sep` and `end`; `sep` and `stop` stand for those
that no argument gives. -/
def TextLayout.text (l : TextLayout) (sep stop : String) (parts : List String) : String :=
  let given (i : Option Nat) := i.bind (parts[·]?)
  let values := parts.zipIdx.filterMap fun (p, i) =>
    if l.sep == some i || l.stop == some i then none else some p
  ((given l.sep).getD sep).intercalate values ++ (given l.stop).getD stop

end MojoGrimoire.Core
