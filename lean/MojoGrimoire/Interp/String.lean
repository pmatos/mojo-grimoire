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
