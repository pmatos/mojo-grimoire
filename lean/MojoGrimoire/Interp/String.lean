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
  | .place r | .temp r | .tempBack _ r => readRef r
  | .value v => pure v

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

/-- Whether the character `c` is the same uppercased (`upper`) or
lowercased. -/
def caseFixed (upper : Bool) (c : Char) : Bool :=
  (if upper then stringUpper else stringLower) c.toString == c.toString

/-- Whether `text` is in the case `upper` says, as `isupper` or
`islower`: no character changes in that case, and one changes in the
other. -/
def stringIsCase (upper : Bool) (text : String) : Bool :=
  text.toList.all (caseFixed upper) && text.toList.any (!caseFixed (!upper) ·)

/-- `text` repeated `n` times, empty for a count below one. -/
def stringRepeat (text : String) (n : Int) : String :=
  String.join (List.replicate n.toNat text)

/-- `text` padded to `width` bytes on the side `side` says, with the
first character of `fill`, or `text` itself when it is that wide. An
empty fill fails as an index out of bounds. -/
def stringJustify (side : JustifySide) (text fill : String) (width : Int) : EvalM String := do
  let len := text.utf8ByteSize
  if width ≤ len then return text
  let some c := fill.toList.head? | fail .indexOutOfBounds
  let pad := width.toNat - len
  let left := match side with
    | .right => pad
    | .left => 0
    | .center => pad / 2
  pure (String.ofList (List.replicate left c) ++ text ++ String.ofList (List.replicate (pad - left) c))

/-- Apply the selected operation. Return a conversion error as data
until the call has released the arguments it borrowed. -/
def stringValue (op : StringOp) (args : List Arg) : EvalM (Except String Value) := do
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
    let .place r := self | stuck "append without a location"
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
  | .repeat, [n] => pure (.ok (.string (stringRepeat text (← asInt (← n.read)))))
  | .justify side, [width, fill] =>
    pure (.ok (.string (← stringJustify side text (← fill.text) (← asInt (← width.read)))))
  | _, _ => stuck "unexpected arguments to a String operation"

/-- Evaluate an ordinary argument list, preserving the lifetime of a
temporary receiver through the operation and releasing it on failure. -/
def stringResult (op : StringOp) (prepare : EvalM (List Pending))
    (load : List Pending → EvalM (List Arg)) (drop : EvalM Unit)
    (finish : List Pending → EvalM Value → List Arg → EvalM Unit) : EvalM Result := do
  let ps ← prepare
  let args ← load ps
  drop
  let r ← stringValue op args
  finish ps (pure (r.toOption.getD .none)) args
  match r with
  | .ok v => pure (.value v)
  | .error msg => throw (.raised msg)

end MojoGrimoire.Interp
