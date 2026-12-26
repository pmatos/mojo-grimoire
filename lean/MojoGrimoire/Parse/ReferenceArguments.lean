import MojoGrimoire.Check.FunValue
import MojoGrimoire.Parse.CallNames

/-!
A method named without a call as an argument (#1821).

Its type would come from the parameter that takes it. So a call that chooses
between several functions, or between several initializers of a type, finds that
none fits, and so does an operator of a type of the language. A call of one
function reports the mismatch of its parameter.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `e` is a method of a value, named without a call (`methodReference`). -/
def isReference (r : Expr × Option Ty) : Bool :=
  match r.1 with
  | .funRef f => (referenceError? f).isSome
  | _ => false

/-- The functions of the prelude that have several forms, or that make a value of
one of several types. -/
def severalForms : List Name := ["len", "range", "min", "max", "Int", "Bool", "String", "Optional", "Error"]

/-- What stands for the call of `f` with the arguments `args`, one of which is a
method named without a call, where `f` has several forms: a call that fits none. In a hole of a t-string
the method is a value by itself, and its error is its own. -/
def referenceGiven? (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  let init := (findStruct prog f).isSome
  let several := if init || (findFun prog f).isSome then init || overloadedFun prog f
    else builtinName prog f && (severalForms.contains f || namedTy f matches .num _)
  guard (several && args.get.any isReference)
  let (l, values) := splitLayout (args.get.map (·.1))
  if let some (e, _) := values.zipIdx.find? fun (e, i) => isReference (e, none) && l.any (·.holes.contains i) then return (.call "String" [e], none)
  return (.call (noMatchName (if init then methodCallee f "__init__" else f)) ((args.get.filter (!isReference ·)).map (·.1)), none)

/-- What stands for the operation `op` of `left`, a value of a type of the
language, on `right`, a method named without a call: a call that fits no form of
the operator, or not the only one, as that of `+` and `*` on a String (#1820). The arms of `and` and `or` are tested, so they are looked at alone. -/
def referenceOperand? (op : BinOp) (left right : Expr × Option Ty) : Option (Expr × Option Ty) := do
  guard (isReference right && op != .and && op != .or)
  let t ← left.2
  guard !(t matches .struct _)
  -- A text has no other operators.
  if t matches .string | .str _ then
    unless compares op || op == .add || op == .mul do return (.binary op left.1 (.int 0), none)
  if t == .string && (op == .add || op == .mul) then return (.call chainMisfit [], none)
  return (.call (methodCallee (typeName t) (operatorNoMatch (binaryMethod op))) [], none)

end MojoGrimoire.Parse
