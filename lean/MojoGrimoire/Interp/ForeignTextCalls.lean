import MojoGrimoire.Check.ForeignTexts
import MojoGrimoire.Core.SystemFiles
import MojoGrimoire.Interp.ForeignHeap

/-!
What the operations on a text for C do, and those on the number of the last
error (#2086, `MojoGrimoire.Check.foreignSig`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The bytes of the text for C that `v` is, without the zero one. -/
def foreignTextBytes (v : Value) : EvalM (List UInt8) := do textAt (← pointerAddress byteTy v)

/-- The address of the text `text` of the program, with a zero byte after it. It has one
place, however often it is used. -/
def literalAddress (text : String) : EvalM Nat := do
  if let some address := (← foreignState).texts.lookup text then return address
  let bytes := text.toUTF8.toList
  let address ← newBlock (bytes.length + 1)
  putText address bytes
  changeForeign fun s => { s with texts := (text, address) :: s.texts }
  pure address

/-- The address of the function `f` of the program, at which nothing can be read. -/
def functionAddress (f : Name) : EvalM Nat := do
  if let some address := (← foreignState).functions.lookup f then return address
  let address ← newBlock 16
  changeForeign fun s => { s with functions := (f, address) :: s.functions }
  pure address

/-- The value of the call `f` with the arguments `args`. -/
def foreignTextResult (f : Name) (args : List Value) : EvalM Value := do
  match f, args with
  | "$literalForC", [.string text] => do return .pointer (.address (← literalAddress text))
  | "$foreignLength", [p] => return .int (← foreignTextBytes p).length
  | "$foreignString", [p] => do pure (.string (← programText (← foreignTextBytes p) "a text for C"))
  | "$foreignRepr", [p] => do
    let bytes := (← foreignTextBytes p) ++ [0]
    pure (.string s!"CStringSpan([{", ".intercalate (bytes.map toString)}])")
  | "$foreignSame", [p, q] => return .bool ((← foreignTextBytes p) == (← foreignTextBytes q))
  | "$errorNumber", [] => return .num (.int (.ofInt .int32 (← foreignState).error))
  | "$setErrorNumber", [n] => do
    noteError (wordOf n)
    pure .none
  | "$errorMessage", [n] => pure (.string (errorMessage (wordOf n)))
  | _, _ => stuck s!"unknown operation {f} on a text for C"
where
  /-- The number that `v` is. -/
  wordOf (v : Value) : Int := if let .num (.int x) := v then x.toInt else 0

end MojoGrimoire.Interp
