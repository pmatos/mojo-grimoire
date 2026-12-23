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

/-- The first argument that gives the layout `l` of a text that goes to a file:
each value then writes its part once, which is twice for `String` (#1821). -/
def TextLayout.fileMark (l : TextLayout) : Expr :=
  match l.mark with
  | .funRef f => .funRef (f ++ " once")
  | e => e

/-- Whether each of the arguments `args` of a `String` writes its part once
(`TextLayout.fileMark`). -/
def writesOnce (args : List Expr) : Bool :=
  match args with
  | .funRef f :: _ => f.startsWith layoutPrefix && f.endsWith " once"
  | _ => false

/-- The first argument that gives the layout `l` of a `print` to one of the
outputs of the program, whose descriptor is the last argument (#1821). -/
def TextLayout.outputMark (l : TextLayout) : Expr :=
  match l.mark with
  | .funRef f => .funRef (f ++ " output")
  | e => e

/-- The first argument of a `print` that stands for `o.write(a, b)` on an
output `o` of the program: the text of each value goes there before the next
value writes its own (#1821). -/
def directMark : Expr := .funRef (layoutPrefix ++ "- - direct")

/-- Whether `args` are those of a write to an output (`directMark`). -/
def writesDirectly (args : List Expr) : Bool :=
  match args with
  | .funRef f :: _ => f == layoutPrefix ++ "- - direct"
  | _ => false

/-- The arguments of a `print` without the descriptor that it writes to, and
the descriptor, if `args` have one (`TextLayout.outputMark`, `directMark`). -/
def splitOutput (args : List Expr) : List Expr × Option Expr :=
  match args with
  | .funRef f :: _ =>
    if f.startsWith layoutPrefix && (f.endsWith " output" || f.endsWith " direct") then
      (args.dropLast, args.getLast?)
    else (args, none)
  | _ => (args, none)

/-- Whether `f` is the name that a layout is written as. -/
def isLayout (f : Name) : Bool := f.startsWith layoutPrefix

/-- The arguments `args` of a `print` or a `String` without their layout,
and the layout, if they have one. -/
def splitLayout (args : List Expr) : Option TextLayout × List Expr :=
  match args with
  | .funRef f :: rest => if !isLayout f then (none, args) else
    match (f.drop layoutPrefix.length).toString.splitOn " " with
    | [a, b] | [a, b, "once"] | [a, b, "output"] | [a, b, "direct"] => (some ⟨a.toNat?, b.toNat?⟩, rest)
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
