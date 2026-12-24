import MojoGrimoire.Check.String
import MojoGrimoire.Core.TextParts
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
  | .whole, [] => pure (.string text)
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

/-- The result of a call that gave `v`: a view is a value of its own, in a
new place. -/
def viewResult (op : StringOp) (v : Value) : EvalM Result :=
  if op matches .view _ then do pure (.ref (← alloc v)) else pure (.value v)

end MojoGrimoire.Interp
