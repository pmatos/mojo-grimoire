import MojoGrimoire.Check.String
import MojoGrimoire.Core.TextParts
import MojoGrimoire.Core.TextSplit
import MojoGrimoire.Interp.Args

/-!
The views of a text (#1820). A view holds the text that it shows: no program
can change what the view was taken from and then use the view, so the two
cannot come apart. The view of the bytes shows a list of them.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The values of the bounds `bs` of a slice, given the values `vs` of the
written ones: none for `None` and for an empty optional value. -/
def boundValues : List TextBound → List Value → EvalM (List (Option Int))
  | [], _ => pure []
  | .absent :: bs, vs => do pure (none :: (← boundValues bs vs))
  | .none :: bs, _ :: vs => do pure (none :: (← boundValues bs vs))
  | .optional :: bs, v :: vs => do
    let .struct _ [(_, held)] := v | stuck "expected an optional value"
    let .list es _ := held | stuck "expected an optional value"
    pure ((← es.toList.head?.mapM asInt) :: (← boundValues bs vs))
  | _ :: bs, v :: vs => do pure (some (← asInt v) :: (← boundValues bs vs))
  | _ :: _, [] => stuck "a slice of a text without its bounds"

/-- The part of `text` at the position `i`, counted in `unit`s. A byte names
the whole codepoint that starts there. -/
def itemOf (unit : TextUnit) (text : String) (i : Int) : Option String :=
  match unit with
  | .byte => (textItem text.toList splitBytes i).map String.singleton
  | .codepoint => (textItem text.toList splitParts i).map String.singleton
  | .grapheme => textItem (graphemes text) splitParts i

/-- The part of `text` between two positions, counted in `unit`s. -/
def sliceOfText (unit : TextUnit) (text : String) (start stop : Option Int) : Option String :=
  match unit with
  | .byte => (textSlice text.toList splitBytes start stop).map String.ofList
  | .codepoint => (textSlice text.toList splitParts start stop).map String.ofList
  | .grapheme => (textSlice (graphemes text) splitParts start stop).map String.join

/-- The value of the view that the operation `op` gives of `text`, with the
values `vs` of its other arguments. -/
def viewValue (op : ViewOp) (text : String) (vs : List Value) : EvalM Value := do
  let part (p : Option String) : EvalM Value := match p with
    | some s => pure (.string s)
    | none => fail .indexOutOfBounds
  match op, vs with
  | .whole, [] | .decode _, [] => pure (.string text)
  | .strip left right false, [] => pure (.string (textStrip asciiSpace left right text))
  | .strip left right true, [.string gone] =>
    pure (.string (textStrip (gone.toList.contains ·) left right text))
  | .remove suffix, [.string affix] => pure (.string (textRemove suffix affix text))
  | .item unit, [i] => do part (itemOf unit text (← asInt i))
  | .slice unit start stop, vs => do
    let [a, b] ← boundValues [start, stop] vs | stuck "a slice of a text without its bounds"
    part (sliceOfText unit text a b)
  | .bytes, [] =>
    let bytes := text.toUTF8.toList.map fun b => Value.num (.ofInt (.int .uint8) b.toNat)
    pure (.view (← alloc (.packed bytes)) 0 bytes.length)
  | _, _ => stuck "unexpected arguments to a view of a text"

/-- The limit that the value `v` sets on the cuts of `split`: none for -1, and
no number below that. -/
def cutLimit (v : Value) : EvalM (Option Nat) := do
  let n ← asInt v
  if n < -1 then fail .indexOutOfBounds
  pure (if n < 0 then none else some n.toNat)

/-- The parts of `text` that the operation `op` cuts it into, with the values
`vs` of its other arguments. -/
def cutText (op : PieceOp) (text : String) (vs : List Value) : EvalM (List String) := do
  match op, vs with
  | .split false false, [] => pure (textSplitSpace none text)
  | .split false true, [max] => do pure (textSplitSpace (← cutLimit max) text)
  | .split true false, [.string sep] => pure (textSplit sep none text)
  | .split true true, [.string sep, max] => do pure (textSplit sep (← cutLimit max) text)
  | .lines, [.bool keep] => pure (textLines keep text)
  | .units unit back, [] =>
    let parts := if unit == .grapheme then graphemes text else text.toList.map String.singleton
    pure (if back then parts.reverse else parts)
  | _, _ => stuck "unexpected arguments to the parts of a text"

/-- The `Codepoint` of the character with the number `n`. -/
def characterValue (n : Nat) : Value := .struct codepointName [("$code", .num (.ofInt (.int .uint32) n))]

/-- The list of the parts that the operation `op` cuts `text` into: views, or
each a `StaticString` when they are parts of what never dies, or the values
of its codepoints or bytes. -/
def pieceValues (op : PieceOp) (lasting : Bool) (text : String) (vs : List Value) : EvalM Value := do
  if let .values bytes := op then
    let parts := if bytes then text.toUTF8.toList.map fun b => Value.num (.ofInt (.int .uint8) b.toNat)
      else text.toList.map fun c => characterValue c.toNat
    return .list (.ofList parts) parts.length
  let parts ← cutText op text vs
  let piece (s : String) : Value := if lasting then .struct staticName [(staticField, .string s)] else .string s
  pure (.list (.ofList (parts.map piece)) parts.length)

/-- The first part of `text` that an iterator over the parts `op` gives, and the
rest of the text after it. -/
def firstPart (op : PieceOp) (text : String) : Option (String × String) :=
  let chars := text.toList
  match op with
  | .units .grapheme back =>
    let parts := graphemes text
    if back then parts.getLast?.map (·, String.join parts.dropLast) else parts.head?.map (·, String.join parts.tail)
  | .units _ true => chars.getLast?.map (·.toString, String.ofList chars.dropLast)
  | _ => chars.head?.map (·.toString, String.ofList chars.tail)

/-- What the operation `op` on an iterator that shows `text` gives, or the
message of the error that it raises. A part that it takes leaves the iterator
with the rest of the text, which `put` stores. -/
def iterValue (op : IterOp) (text : String) (put : String → EvalM Unit) : EvalM (Except String Value) := do
  let value (s : String) : EvalM Value := do
    let .list es _ ← pieceValues op.pieces op.lasting s [] | stuck "the parts of a text are no list"
    pure (es.toList.headD .uninit)
  let optional (vs : List Value) : Value := .struct (optionalName op.partName) [(heldField, .packed vs)]
  match op.step with
  | .make | .rest => pure (.ok (.string text))
  | .length => do
    let .list es _ ← pieceValues op.pieces false text [] | stuck "the parts of a text are no list"
    pure (.ok (.int es.length))
  | .next | .stray =>
    let some (s, rest) := firstPart op.pieces text | return .error "StopIteration"
    put rest
    pure (.ok (← value s))
  | .maybe =>
    let some (s, rest) := firstPart op.pieces text | return .ok (optional [])
    put rest
    pure (.ok (optional [← value s]))
  | .peek =>
    let some (s, _) := firstPart op.pieces text | return .ok (optional [])
    pure (.ok (optional [← value s]))

/-- The result of a call that gave `v`: a view, or a list of views, is a value
of its own, in a new place. -/
def viewResult (op : StringOp) (v : Value) : EvalM Result :=
  if op.signature.origin.isSome then do pure (.ref (← alloc v)) else pure (.value v)

end MojoGrimoire.Interp
