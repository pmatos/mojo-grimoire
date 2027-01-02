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
  | "turn", [.int x, .int k] => some (.ofNumber (.int (x.rotate k.toInt)))
  | "root", [.int x] => some (.ofNumber (.int x.root))
  | "scale", [.float x, .int e] => some (.ofNumber (.float (x.scaleBy e.toInt)))
  | "next", [.float x, .float y] => some (.ofNumber (.float (x.next y)))
  | "fma", [.float x, .float y, .float z] =>
    some (.ofNumber (.float (.round x.format ((x.value.mul y.value).add z.value))))
  | g, [.int x] => do some (.ofNumber (.int (.ofInt x.kind ((← bitFunctionTable.lookup g) x))))
  | "hassin", [.float x] => some (.bool (x.sine? 0).isSome)
  | "hascos", [.float x] => some (.bool (x.sine? 1).isSome)
  | g, [.float x] => do
    if knownFunctions.contains g then return .ofNumber (.float (← x.exact? g))
    if g.startsWith "has" then return .bool (x.exact? (g.drop 3).toString).isSome
    if let some h := scalarFunctions.lookup g then return .ofNumber (.float (← h x))
    some (.ofNumber (.float (.round x.format ((← floatFunctions.lookup g) x.value))))
  | g, [.float x, .float y] => do
    if knownPairFunctions.contains g then return .ofNumber (.float (← x.exactPair? g y))
    if g.startsWith "has" then return .bool (x.exactPair? (g.drop 3).toString y).isSome
    some (.ofNumber (.float (.round x.format ((← floatPairFunctions.lookup g) x.value y.value))))
  | _, _ => none

/-- The code that the callee `f` ends the run with, of the arguments `args`, if
it is the call that does (#1906). -/
def stopCode? (f : Name) (args : List Value) : Option Int := do
  guard ((← Check.numberCall? f).1 == "stop")
  let [Number.int code] ← args.mapM Value.number? | none
  pure code.toInt

/-- The operation on indices that the callee `f` is, if it is one (#2505). -/
def indexCall? (f : Name) : Option Name := (Check.numberCall? f).bind (Check.indexFunction? ·.1)

/-- The result of the operation `op` on the indices `args`, if it has one. `sizeof` has none while the
program is built. -/
def indexValue (phase : IndexPhase) (op : Name) (args : List Value) : Option Value := do
  match op, ← args.mapM (·.number?) with
  | "sizeof", [] => if phase == .running then some (.intLit 64) else none
  | "folded", [a] | "kept", [a] => (Value.intLit ·) <$> a.toInt?
  | op, [a, b] => (indexResult phase op (← a.toInt?) (← b.toInt?)).map (.intLit <| wrap ·)
  | _, _ => none

/-- The step of an atomic value, or the fence, that the callee `f` is (#2069):
`enter` begins an operation, and `leave` ends it. -/
def atomicStep? (f : Name) : Option Name :=
  (Check.numberCall? f).bind fun (g, _) => if ["enter", "leave", "fence"].contains g then some g else none

end MojoGrimoire.Interp
