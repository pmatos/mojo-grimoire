import MojoGrimoire.Core.Syntax

/-!
The keywords of `print` and of `String` (#1740): `sep`, the text between
two values, and `end`, the text after the last one.

The two keywords are evaluated in the order of the text with the values, so
a program holds them among the arguments, in that order. A first argument
that no source can write, the layout, says which of the others they are.

The texts and the holes of a t-string among the values are arguments too
(#1820), which the layout joins: `print` writes no `sep` before those that go on
a t-string.
-/

namespace MojoGrimoire.Core

/-- Which of the arguments of a `print` or a `String` are its `sep` and its
`end`, by their places in the text, which go on the text of the one before
them, and which are holes of a t-string. -/
structure TextLayout where
  sep : Option Nat := none
  stop : Option Nat := none
  joined : List Nat := []
  holes : List Nat := []
  deriving BEq, Repr

/-- The start of the name that a layout is written as. -/
def layoutPrefix : String := "$layout "

/-- The first argument that gives the layout `l`. -/
def TextLayout.mark (l : TextLayout) : Expr :=
  let place (i : Option Nat) := i.elim "-" toString
  let places (is : List Nat) := ",".intercalate (is.map toString)
  .funRef (layoutPrefix ++ " ".intercalate [place l.sep, place l.stop, places l.joined, places l.holes])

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

/-- The first argument, for the layout `l`, of a `print` that stands for `o.write(a, b)` on an
output `o` of the program: each piece of the text goes there as it is written
(#1821, #2056). -/
def TextLayout.directMark (l : TextLayout) : Expr :=
  match l.mark with
  | .funRef f => .funRef (f ++ " direct")
  | e => e

/-- Whether `args` are those of a write to an output (`TextLayout.directMark`). -/
def writesDirectly (args : List Expr) : Bool :=
  match args with
  | .funRef f :: _ => f.startsWith layoutPrefix && f.endsWith " direct"
  | _ => false

/-- The arguments of a `print` without the descriptor that it writes to, and
the descriptor, if `args` have one (`TextLayout.outputMark`, `TextLayout.directMark`). -/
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
    -- The word at the end, if there is one, says where the text goes.
    | [a, b] | [a, b, _] => (some { sep := a.toNat?, stop := b.toNat? }, rest)
    | [a, b, js, hs] | [a, b, js, hs, _] =>
      let places (s : String) := (s.splitOn ",").filterMap (·.toNat?)
      (some ⟨a.toNat?, b.toNat?, places js, places hs⟩, rest)
    | _ => (none, args)
  | _ => (none, args)

/-- What a `print` or a `String` writes, in order, where `parts` are its
arguments and `l` says which are `sep` and `end`; `sep` and `stop` stand for those
that no argument gives. -/
def TextLayout.order {α : Type} (l : TextLayout) (sep stop : α) (parts : List α) : List α :=
  let given (i : Option Nat) := i.bind (parts[·]?)
  let values := parts.zipIdx.foldr (init := []) fun (p, i) after =>
    if l.sep == some i || l.stop == some i then after
    else match after with
      | q :: rest => if l.joined.contains (i + 1) then (p :: q) :: rest else [p] :: q :: rest
      | [] => [[p]]
  [(given l.sep).getD sep].intercalate values ++ [(given l.stop).getD stop]

/-- The text that the arguments write, where `parts` gives what each one
writes (`TextLayout.order`). -/
def TextLayout.text (l : TextLayout) (sep stop : String) (parts : List String) : String :=
  String.join (l.order sep stop parts)

/-- Whether the arguments after the layout `l` are one t-string, which `String`
writes once: it writes any other arguments twice, first to find how long the text
is. -/
def TextLayout.single (l : TextLayout) (args : List Expr) : Bool :=
  !(l.joined.isEmpty && l.holes.isEmpty) && l.sep.isNone && l.stop.isNone && l.joined.length + 1 == args.length

/-- Whether the argument at the place `i` among `args`, the layout included,
is a hole of a t-string. -/
def isHole (args : List Expr) (i : Nat) : Bool :=
  i != 0 && (splitLayout args).1.any (·.holes.contains (i - 1))

/-- Whether the argument at the place `i` among `args`, the layout included,
is a `sep` or an `end`. -/
def isBetween (args : List Expr) (i : Nat) : Bool :=
  i != 0 && (splitLayout args).1.any fun l => l.sep == some (i - 1) || l.stop == some (i - 1)

/-- The places of the `sep` and the `end` among the arguments after `e`, where `places` are those from `e` on. A layout
tells them. -/
def placesAfter (places : List Nat) (e : Expr) : List Nat :=
  match e with
  | .funRef _ => ((splitLayout [e]).1.map fun l => l.sep.toList ++ l.stop.toList).getD []
  | _ => places.filterMap fun i => if i == 0 then none else some (i - 1)

end MojoGrimoire.Core
