import MojoGrimoire.Check.TextPieces

/-!
The iterators over a text as values (#1820).

`s.codepoints()` gives a value, an iterator, that a program can keep in a
variable, ask for its length and take parts from one by one. It shows the part
of the text that is still to come, so it is a view of the text and follows the
rules of one. Its value is that rest.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a program does with an iterator over a text: `make` it, count the
parts that are left, view the `rest` of the text, take the `next` part, where
there may be none (`maybe`), or only look at it (`peek`). No program may take
the next part of an iterator that no place holds (`stray`), as nothing could
keep the rest. -/
inductive IterStep where
  | make
  | length
  | rest
  | next
  | maybe
  | peek
  | stray
  deriving BEq

/-- The name of the operation `s`, before that of the method that makes the
iterator. No program can write one but that of the method alone. -/
def IterStep.mark : IterStep → String
  | .make => ""
  | .length => "$len."
  | .rest => "$rest."
  | .next => "$next."
  | .maybe => "$maybe."
  | .peek => "$peek."
  | .stray => "$stray."

/-- An operation on an iterator over a text: the `step`, the name of the method
`piece` that makes the iterator (`loopedPieces`), and whether the text never
dies (`lasting`). -/
structure IterOp where
  step : IterStep
  piece : Name
  lasting : Bool
  deriving BEq

/-- The method name of the operation. -/
def IterOp.method (op : IterOp) : Name := op.step.mark ++ op.piece ++ (if op.lasting then lastingMark else "")

/-- The operation of the method name `m` (`IterOp.method`). -/
def IterOp.ofMethod (m : Name) : Option IterOp :=
  let (m, lasting) := match m.dropSuffix? lastingMark with
    | some m => (m.toString, true)
    | none => (m, false)
  loopedPieces.findSome? fun (piece, _) =>
    ([.make, .length, .rest, .next, .maybe, .peek, .stray].find? (·.mark ++ piece == m)).map (⟨·, piece, lasting⟩)

/-- The parts that the iterator gives. -/
def IterOp.pieces (op : IterOp) : PieceOp := (loopedPieces.lookup op.piece).getD (.values false)

/-- How the type of an iterator over a text starts, whose elements are of a
type that no program can write. -/
def iterMark : String := "$text."

/-- The type of the iterator that the operation makes or takes. -/
def IterOp.ty (op : IterOp) : Ty := .listIter (.struct (iterMark ++ { op with step := .make }.method)) (.view .reading)

/-- The making of the iterator of the type `t`, if it is one over a text. -/
def textIter? : Ty → Option IterOp
  | .listIter (.struct n) (.view _) => (n.dropPrefix? iterMark).bind fun m => IterOp.ofMethod m.toString
  | _ => none

/-- Whether `t` is the type of an iterator over a text. -/
def isTextIter (t : Ty) : Bool := (textIter? t).isSome

/-- The name of the type of the iterator that the operation makes. -/
def IterOp.typeName (op : IterOp) : Name :=
  match op.pieces with
  | .values bytes => if bytes then "BytesIter" else "CodepointsIter"
  | .units .grapheme _ => "GraphemeSliceIter"
  | _ => "CodepointSliceIter"

/-- The type of a part that the iterator gives. -/
def IterOp.part (op : IterOp) : Ty := op.pieces.part op.lasting

/-- The operation that the method `m` of an iterator over a text is. An iterator
over bytes gives the parts that are left only all at once here, and one that
may give no view gives it no optional value. The iterator is `held` when a place holds it. -/
def IterOp.member (op : IterOp) (held : Bool) (m : Name) : Option IterOp := do
  let step ← match m with
    | "__len__" => some IterStep.length
    | "__next__" => some .next
    | "next" => some .maybe
    | "peek_next" => some .peek
    | _ => none
  guard (step == .length || !(op.pieces matches .values true))
  guard (step == .length || step == .next || op.pieces matches .values _)
  return { op with step := if !held && (step == .next || step == .maybe) then .stray else step }

/-- The members of an iterator over a text that no operation here covers. A
method with a name like `__eq__` is one too, also where the iterator has none. -/
def IterOp.unmodelled (op : IterOp) (m : Name) : Bool :=
  let has := ["bounds", "nth", "count"].contains m || match op.pieces with
    | .values true => m == "__next__"
    | .values false => m == "_slice"
    | .units .codepoint _ => ["next", "peek_next", "next_back", "peek_back", "_slice"].contains m
    | _ => ["next", "next_back", "peek_back", "_slice"].contains m
  (has || m.startsWith "__" && m != "__iter__") && (op.member true m).isNone

/-- Whether the operation can raise: `__next__` does when no part is left. -/
def IterOp.raises (op : IterOp) : Bool := op.step == .next

/-- The text that names the type of a part that is a value (`optionalName`). -/
def IterOp.partName (op : IterOp) : String :=
  match op.part with
  | .num t => t.name
  | .struct s => s
  | _ => ""

/-- The parameters of the operation and its result, and whether that is a view
of what the text or the iterator shows. The iterator moves on by itself, as
the text stays the same: that is no change of what a view shows. -/
def IterOp.params (op : IterOp) : List Param × Ty × Bool :=
  let self (conv : Conv) : List Param := [⟨conv, "self", op.ty⟩]
  match op.step with
  | .make => ([⟨.read, "self", .string⟩], op.ty, true)
  | .length => (self .read, .int, false)
  | .rest => (self .ref, textSpan, true)
  | .next => (self .ref, op.part, op.part == textSpan)
  | .stray => (self .mutable, op.part, op.part == textSpan)
  | .maybe => (self .ref, .struct (optionalName op.partName), false)
  | .peek => (self .read, .struct (optionalName op.partName), false)

end MojoGrimoire.Check
