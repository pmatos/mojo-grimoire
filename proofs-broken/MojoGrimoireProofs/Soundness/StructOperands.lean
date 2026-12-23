import MojoGrimoireProofs.Soundness.InitializerGrammar

/-! Scalar operands of the shared grammar may use an ordinary scalar
local, read a known list element, read a scalar struct field, or call a
function with arguments of the same fragment. A struct may be constructed
as an argument when its fields and constructor meet the same restrictions.
A call can also pass a read-only struct parameter or a struct field
of that parameter to another read-only struct parameter. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- A function of the program that runs no code of a struct is no
construction. -/
theorem constructs_free {prog : Program} {f : Name} (free : structFree prog f = true) :
    constructs prog f = false := by
  have none : findStruct prog f = none := by simpa [structFree] using (Bool.and_eq_true_iff.mp free).1
  simp [constructs, none]

/-- An expression of the fragment is an argument of it. -/
theorem opArg_of_expr {prog : Program} {P : List (Name × Ty)} {e : Expr}
    (h : opExpr prog P e = true) : opArg prog P e = true := by
  cases e with
  | call f args =>
    have free : structFree prog f = true := by simp only [opExpr, Bool.and_eq_true] at h; exact h.1.2
    simp [opArg, constructs_free free, h]
  | _ => simpa [opArg] using h

mutual
/-- A scalar expression whose calls run no code of a struct is an
expression of the fragment in a function with no struct parameters. -/
theorem opExpr_of_scalar {prog : Program} : (e : Expr) → scalarExpr e = true →
    callsFree prog e = true → opExpr prog [] e = true
  | .int _, _, _ | .bool _, _, _ | .place (.var _), _, _ => by simp [opExpr]
  | .call f args, scalar, free => by
    simp only [callsFree, Bool.and_eq_true] at free
    simp [opExpr, free.1, List.lookup, opActuals_of_args (opArgs_of_scalar args (scalarCall_args scalar) free.2)]
  | .unary _ a, scalar, free => by simpa [opExpr] using opExpr_of_scalar a scalar free
  | .binary _ a b, scalar, free => by
    simp only [scalarExpr, Bool.and_eq_true] at scalar
    simp only [callsFree, Bool.and_eq_true] at free
    simp [opExpr, opExpr_of_scalar a scalar.1 free.1, opExpr_of_scalar b scalar.2 free.2]
  | .place (.field ..), scalar, _ | .place (.index ..), scalar, _
  | .place (.transferred _), scalar, _ | .str _, scalar, _ | .transfer _, scalar, _
  | .copy _, scalar, _ | .method .., scalar, _ | .list .., scalar, _
  | .listInit .., scalar, _ | .withDrops .., scalar, _ | .temp .., scalar, _ => by
    simp [scalarExpr] at scalar

/-- Scalar arguments whose calls run no code of a struct are arguments of
the fragment in a function with no struct parameters. -/
theorem opArgs_of_scalar {prog : Program} : (args : List Expr) → scalarArgs args = true →
    callsFreeArgs prog args = true → opArgs prog [] args = true
  | [], _, _ => by simp [opArgs]
  | a :: rest, scalar, free => by
    simp only [scalarArgs, Bool.and_eq_true] at scalar
    simp only [callsFreeArgs, Bool.and_eq_true] at free
    simp [opArgs, opArg_of_expr (opExpr_of_scalar a scalar.1 free.1),
      opArgs_of_scalar rest scalar.2 free.2]
end

end MojoGrimoire.Soundness
