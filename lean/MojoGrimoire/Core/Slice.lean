import MojoGrimoire.Core.Syntax

/-!
A slice `p[a:b:c]` is, as Mojo makes it, a call of `p`'s getter: the method
call `Expr.method p name args`, whose arguments are the parts that are
written, in order, and whose name records which parts those are (#1225).
The name holds `[` and `:`, which no name of a source program has. A slice
that is assigned or augmented is a call of another such name, which only
the checker meets.

The types of the parts, not their text, choose the getter that the slice
calls, so inference also records in the name which parts have the type
`None` (`MojoGrimoire.Parse.sliceName`). A slice with a third part that is
not `None` is strided; any other is contiguous.
-/

namespace MojoGrimoire.Core

/-- One part of a slice, its start, its end or its step: not written,
written, written with the type `None`, which counts as omitted, an
`Optional[Int]`, omitted when it is empty, or one that fits no getter: a
start or an end that is a list literal or a number of a type other than
`Int`, or a step that is an `Optional[Int]`. -/
inductive SlicePart where
  | absent
  | given
  | noneTyped
  | optional
  | unfit
  deriving DecidableEq, Repr

/-- The three parts of a slice. -/
structure Slice where
  start : SlicePart
  stop : SlicePart
  step : SlicePart
  deriving DecidableEq, Repr

/-- The parts, in order. -/
def Slice.parts (s : Slice) : List SlicePart := [s.start, s.stop, s.step]

/-- The parts that are written, in order, each with the name that the
standard library's `Slice` gives it. -/
def Slice.written (s : Slice) : List (Name × SlicePart) :=
  (["start", "end", "step"].zip s.parts).filter (·.2 != .absent)

/-- A slice is strided when its step is written and is not `None`. Only the
slice that a value of the type `Slice` is has an optional step. -/
def Slice.strided (s : Slice) : Bool := s.step != .absent && s.step != .noneTyped

/-- The name of the struct that the type `Slice` of the prelude is, which no
program can write. -/
def sliceTyName : Name := "Slice[]"

/-- What a slice's name records of one part. -/
def SlicePart.mark : SlicePart → String
  | .absent => ""
  | .given => "i"
  | .noneTyped => "n"
  | .optional => "o"
  | .unfit => "l"

/-- What a slice's names record of its parts. -/
def Slice.marks (s : Slice) : String :=
  "[" ++ s.start.mark ++ ":" ++ s.stop.mark ++ ":" ++ s.step.mark ++ "]"

/-- The method that the slice `s` calls. -/
def Slice.name (s : Slice) : Name := "__getitem__" ++ s.marks

/-- The slice that a list becomes where it is assigned to a variable that holds
a view (#1225): that of the whole, whose start is `None`. A program writes no
such slice, since the parser drops a literal `None`, so an assignment knows
the converted list from the slice `xs[:]`, which has an error of its own. -/
def convertedSlice : Slice := ⟨.noneTyped, .absent, .absent⟩

/-- The method that stands for an assignment to the slice `s`. -/
def Slice.storeName (s : Slice) : Name := "__setitem__" ++ s.marks

/-- Every slice. -/
def allSlices : List Slice :=
  let bounds : List SlicePart := [.absent, .given, .noneTyped, .optional, .unfit]
  let steps : List SlicePart := [.absent, .given, .noneTyped, .optional, .unfit]
  bounds.flatMap fun a => bounds.flatMap fun b => steps.map fun c => ⟨a, b, c⟩

/-- The slice whose getter the method name `m` is, if it is one. -/
def sliceOf (m : Name) : Option Slice := allSlices.find? (·.name == m)

/-- The slice an assignment to which the method name `m` is, if it is
one. -/
def storeOf (m : Name) : Option Slice := allSlices.find? (·.storeName == m)

/-- The slice that the method name `m` calls or assigns to, if it does. -/
def sliced (m : Name) : Option Slice := sliceOf m <|> storeOf m

/-- The method that a misfit of the call of `m` names: `__getitem__` for a
slice and for an assignment to one. -/
def getterName (m : Name) : Name := if (sliced m).isSome then "__getitem__" else m

/-- The hidden variable of the list that the argument `e` shows, when `e` is
the view of a literal (#1225). -/
def literalShown : Expr → Option Name
  | .method (.deref _ (.temp x (.list ..))) _ _ => some x
  | .withDrops e .. => literalShown e
  | _ => none

end MojoGrimoire.Core
