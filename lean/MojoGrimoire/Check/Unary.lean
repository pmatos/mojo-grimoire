import MojoGrimoire.Check.PointerCalls
import MojoGrimoire.Check.Compare

/-!
The type of a unary operation, and of the conversion to a number type that
`T(e)` is, for `MojoGrimoire.Check.checkExprAs`. A method that the type of
the operand lacks is found before the operand is read
(`unaryOperandMisfit`). A number type has every operator's method, and one
that it does not support breaks a constraint, which the compiler finds
once it builds the function for the program (#1331, #1028).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error of the operator `op` on the operand `a` of type `ta`, found
from the type alone: a method that the type lacks. That of a literal comes once
the literal is built, its copies included (`methodUnaryTy`): `not [m]` copies `m`. Both `~x` and the
inversion of a struct test's result (#420) need `__invert__`. A number
type has an initializer from another number and from a `Bool` alone, but a
floating-point one also has one from an `Intable` struct, whose constraint
it does not meet. Other
operators use `unaryMisfit`. -/
def unaryOperandMisfit (prog : Program) (op : UnOp) (a : Expr) (ta : Option Ty) :
    Option CheckError :=
  let built := (a matches .list .. | .withDrops (.list ..) ..) && !(op matches .cast _)
  if built then none else
  match op with
  | .invert =>
    match ta with
    | some t => if invertible prog t then none else some (.missingMethod t "__invert__")
    | none => none
  | .cast t =>
    match ta with
    | none | some (.num _) | some .bool | some .unknown => none
    | some u =>
      if t.isFloat && conformsTo prog u "Intable" then some (.violatedConstraint (.num t) "__init__")
      else some (.noMatchingInit (.num t))
  | _ => unaryMisfit prog op ta

/-- The type of the result of the operator `op` on the operand `a` of type
`ta`: a method that the type lacks first, then `unaryTy`. Inversion
uses `invertTy` for both `~x` and what a struct test gives.
An `Int` gives an `Int`, a `Bool` a
`Bool`, and a struct its method's result, where a type without
`__invert__` is `missingMethod` (#420). -/
def methodUnaryTy (prog : Program) (op : UnOp) (_a : Expr) (ta : Ty) : Except CheckError Ty :=
  match op with
  | .invert => invertTy prog ta
  | .cast _ => unaryTy op ta
  | _ =>
    match unaryMisfit prog op (some ta) with
    | some err => throw err
    | none => unaryTy op ta

/-- For operators other than inversion and conversion, `unaryOperandMisfit` is the misfit
of the operand type, and `methodUnaryTy` gives `unaryTy`'s result. -/
theorem methodUnaryTy_of_not_invert (prog : Program) (op : UnOp) (a : Expr) (ta : Ty)
    (h : op ≠ .invert) (hc : ∀ t, op ≠ .cast t) :
    methodUnaryTy prog op a ta =
      (match unaryMisfit prog op (some ta) with
        | some err => throw err
        | .none => unaryTy op ta) := by
  simp [methodUnaryTy]

/-- The type of the operation `op` on the operand `a` of type `ta`
(`methodUnaryTy`), and then, once the function is built for the program,
the constraint of a number's operator (`unaryConstraint`). Whether a value holds is
asked of it by its method `__bool__`, which may change what its pointers lead to (`reachedReceiver`). -/
def checkedUnaryTy (prog : Program) (op : UnOp) (a : Expr) (ta : Ty) : CheckM Ty := do
  let t ← lift (methodUnaryTy prog op a ta)
  (unaryConstraint op a ta).forM instThrow
  if op matches .truth | .not then for q in ← reachedReceiver prog ta "__bool__" a do changePlace prog q
  pure t

end MojoGrimoire.Check
