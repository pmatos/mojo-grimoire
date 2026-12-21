import MojoGrimoire.Core.StringCase
import MojoGrimoire.Core.StringAffix
import MojoGrimoire.Core.Integer
import MojoGrimoire.Interp.Args

/-!
The stored String operations. Their arguments have been evaluated,
including any effect on a borrowed receiver. An append changes its
destination only after reading both operands.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Load a borrowed argument at the call, after evaluating the others. -/
def Arg.read : Arg → EvalM Value
  | .place r | .temp r | .tempWith r _ _ => readRef r
  | .value v => pure v

/-- The cell that an argument passed by reference names: a place or a
temporary, which a `mut` parameter changes. -/
def Arg.cell : Arg → Option Ref
  | .place r | .temp r | .tempWith r _ _ => some r
  | .value _ => none

/-- The text of a String argument. -/
def Arg.text (a : Arg) : EvalM String := do
  let .string text ← a.read | stuck "expected a String"
  pure text

/-- The number of non-overlapping occurrences of the nonempty `sub` in
`s`, from the left, given `n` steps, as many as `s` has characters. -/
def countIn (sub : List Char) : Nat → List Char → Nat
  | 0, _ | _, [] => 0
  | n + 1, s@(_ :: rest) =>
    if sub.isPrefixOf s then 1 + countIn sub n (s.drop sub.length) else countIn sub n rest

/-- The occurrences of `sub` in `text` that `count` gives: the empty
text occurs once more than `text` has bytes. -/
def stringCount (text sub : String) : Nat :=
  if sub.isEmpty then text.utf8ByteSize + 1 else countIn sub.toList text.length text.toList

/-- Whether `text` is in the case `upper` says, as `isupper` or
`islower`: no character changes in that case, and one changes in the
other. Each character converts on its own to a nonempty text, so the
whole text changes exactly when one of its characters does. -/
def stringIsCase (upper : Bool) (text : String) : Bool :=
  let (same, other) := if upper then (stringUpper, stringLower) else (stringLower, stringUpper)
  same text == text && other text != text

/-- `text` repeated `n` times, empty for a count below one or for empty
`text`. A result of more bytes than the `fuel` left stops the run. -/
def stringRepeat (fuel : Nat) (text : String) (n : Int) : EvalM String := do
  if text.isEmpty then return ""
  if fuel < n.toNat * text.utf8ByteSize then fail .outOfFuel
  pure (Nat.repeat (· ++ text) n.toNat "")

/-- `text` padded to `width` bytes on the side `side` says, with the
first character of `fill`, or `text` itself when it is that wide. An
empty fill fails as an index out of bounds. A fill that starts past
ASCII pads with its first byte alone, which is not text, so it is
outside the subset. Padding of more bytes than the `fuel` left stops
the run. -/
def stringJustify (fuel : Nat) (side : JustifySide) (text fill : String) (width : Int) :
    EvalM String := do
  let len := text.utf8ByteSize
  if width ≤ len then return text
  let some c := fill.toList.head? | fail .indexOutOfBounds
  unless c.toNat < 128 do throw (.outside "a fill that does not start with an ASCII character")
  let pad := width.toNat - len
  if fuel < pad then fail .outOfFuel
  let left := match side with
    | .right => pad
    | .left => 0
    | .center => pad / 2
  pure (("".pushn c left ++ text).pushn c (pad - left))

/-- The characters `s` with each non-overlapping occurrence of the
nonempty `old` replaced by `new`, from the left, given `n` steps, as
many as `s` has characters. -/
def replaceIn (old new : List Char) : Nat → List Char → List Char
  | 0, s => s
  | _, [] => []
  | n + 1, s@(c :: rest) =>
    if old.isPrefixOf s then new ++ replaceIn old new n (s.drop old.length)
    else c :: replaceIn old new n rest

/-- `text` with each non-overlapping occurrence of `old` replaced by
`new`, from the left. The empty text occurs before each character, but
not at the end, so `"ab"` gives `-a-b` for `-`, and empty text stays
empty (`string-members/replace_*`). -/
def stringReplace (text old new : String) : String :=
  if old.isEmpty then String.join (text.toList.map fun c => new.push c)
  else String.ofList (replaceIn old.toList new.toList text.length text.toList)

/-- Apply the selected operation with the `fuel` left. Return a
conversion error as data until the call has released the arguments it
borrowed. -/
def stringValue (fuel : Nat) (op : StringOp) (args : List Arg) : EvalM (Except String Value) := do
  let self :: rest := args | stuck "String operation without a receiver"
  let text ← self.text
  match op, rest with
  | .copy, [] => pure (.ok (.string text))
  | .upper, [] => pure (.ok (.string (stringUpper text)))
  | .lower, [] => pure (.ok (.string (stringLower text)))
  | .byteLength, [] => pure (.ok (.int text.utf8ByteSize))
  | .truth, [] => pure (.ok (.bool (!text.isEmpty)))
  | .toInt, [] => pure ((intOfString text).map Value.int)
  | .add, [other] => pure (.ok (.string (text ++ (← other.text))))
  | .append, [other] =>
    let some r := self.cell | stuck "append without a location"
    writeRef r (.string (text ++ (← other.text)))
    pure (.ok .none)
  | .compare test, [other] =>
    let some result := ordered test (compare text (← other.text)) | stuck "expected a comparison"
    pure (.ok (.bool result))
  | .startsWith, [other, start, stop] | .endsWith, [other, start, stop] =>
    let word ← other.text
    let first ← asInt (← start.read)
    let last ← asInt (← stop.read)
    pure (.ok (.bool (stringAffixMatches text word first last (op matches .endsWith))))
  | .count, [sub] => pure (.ok (.int (stringCount text (← sub.text))))
  | .countCodepoints, [] => pure (.ok (.int text.length))
  | .isUpper, [] => pure (.ok (.bool (stringIsCase true text)))
  | .isLower, [] => pure (.ok (.bool (stringIsCase false text)))
  | .isAsciiDigit, [] => pure (.ok (.bool (!text.isEmpty && text.all Char.isDigit)))
  | .repeat, [n] => pure (.ok (.string (← stringRepeat fuel text (← asInt (← n.read)))))
  | .justify side, [width, fill] =>
    pure (.ok (.string (← stringJustify fuel side text (← fill.text) (← asInt (← width.read)))))
  | .replace, [old, new] => pure (.ok (.string (stringReplace text (← old.text) (← new.text))))
  | _, _ => stuck "unexpected arguments to a String operation"

/-- Evaluate an ordinary argument list, preserving the lifetime of a
temporary receiver through the operation and releasing it on failure. -/
def stringResult (fuel : Nat) (op : StringOp) (prepare : EvalM (List Pending))
    (load : List Pending → EvalM (List Arg)) (drop : EvalM Unit)
    (finish : List Pending → EvalM Value → List Arg → EvalM Unit) : EvalM Result := do
  let ps ← prepare
  let args ← load ps
  drop
  let r ← stringValue fuel op args
  finish ps (pure (r.toOption.getD .none)) args
  match r with
  | .ok v => pure (.value v)
  | .error msg => throw (.raised msg)

end MojoGrimoire.Interp
