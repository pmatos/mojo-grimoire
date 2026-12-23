import MojoGrimoire.Check.NumberCalls
import MojoGrimoire.Core.TextSearch
import MojoGrimoire.Interp.Value

/-!
What the functions of numbers that no operator gives return (#1824,
`MojoGrimoire.Check.numberSig`).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The value of the function of numbers that the callee `f` names, of the
arguments `args`. -/
def numberResult (f : Name) (args : List Value) : Option Value := do
  let (g, _) ← Check.numberCall? f
  let xs : List Number ← args.mapM (·.number?)
  match g, xs with
  | "digits", [.int x, .int b] => some (.string (magnitudeDigits b.toInt.toNat x))
  | "chr", [.int x] => (codepoint? x.toInt).map fun c => .string c.toString
  | "haschr", [.int x] => some (.bool (codepoint? x.toInt).isSome)
  | "powmod", [.int b, .int e, .int m] => (b.powMod? e m).map fun x => .ofNumber (.int x)
  | "haspowmod", [.int b, .int e, .int m] => some (.bool (b.powMod? e m).isSome)
  | g, [.float x] => do some (.ofNumber (.float (.round x.format ((← wholeFunctions.lookup g) x.value))))
  | _, _ => none

end MojoGrimoire.Interp
