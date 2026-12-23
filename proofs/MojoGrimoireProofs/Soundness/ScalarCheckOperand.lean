import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.ScalarProgram
import MojoGrimoireProofs.Soundness.StructElab
import MojoGrimoireProofs.Soundness.StructReadCheck
import MojoGrimoireProofs.Check.CallCases

/-! Reading the operand forms of the fragment in the executable checker:
literals, variables, reads of fields and of list elements, calls of
functions and constructions, and operators. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open CheckReads

namespace ScalarCheck

/-- A place of fields has no drops. -/
theorem placeDrops_fields {x : Name} : ∀ {p : Place} {steps : List Interp.Step},
    fieldSteps p = some (x, steps) → placeDrops p = []
  | .var _, _, _ => Check.placeDrops_var _
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    rw [Check.placeDrops_field]
    exact placeDrops_fields hq
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

theorem scalarEmptyList {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    emptyList e = false := by
  cases e <;> first | rfl | simp [opArg, opExpr] at h

/-- The test of an operand by the `__bool__` of a struct that the program
does not declare checks nothing: a call `S.__bool__(e)` is an ordinary
call. -/
theorem testOperand_none {prog : Program} {s : Name} (none : findStruct prog s = .none) (e : Expr)
    (isLeft : Bool) (pass : Option (Ty × Check.State × Check.State)) :
    testOperand prog s e isLeft pass = pure () := by
  simp [testOperand, none]

/-- The struct whose `__bool__` an operand whose calls run no code of a
struct would test is not one of the program's. -/
theorem boolTest_free {prog : Program} {P : List (Name × Ty)} {e x : Expr} {s : Name}
    (free : opArg prog P e = true) (h : boolTest e = some (s, x)) : findStruct prog s = .none := by
  unfold boolTest at h
  split at h
  · rename_i f y
    split at h
    · rename_i hm
      cases h
      rcases (opArg_call free).1 with callee | cons
      · exact methodStruct_free callee hm
      · simp [calleeMethod_constructs cons] at hm
    · cases h
  · cases h

theorem scalarOperandFit {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true)
    (op : BinOp) (t : Option Ty) (left : Bool) :
    operandFit prog op e t left = pure none := by cases e <;> first | rfl | simp [opArg, opExpr] at h

theorem scalarHeldCopy {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    heldCopy prog e = pure false := by cases e <;> first | rfl | simp [opArg, opExpr] at h

theorem scalarHeldLeft {prog : Program} {P : List (Name × Ty)} {a b : Expr} (ha : opArg prog P a = true)
    (hb : opArg prog P b = true) (op : BinOp) (typeA typeB : CheckM Ty) :
    heldLeft prog op a b typeA typeB = pure none := by
  simp [heldLeft, conversionConstraint, convertedConstraint, Check.rejectMisfit, scalarHeldCopy ha,
    scalarHeldCopy hb]

theorem scalarKeepsBefore {prog : Program} {P : List (Name × Ty)} {a b : Expr} (ha : opArg prog P a = true)
    (hb : opArg prog P b = true) (op : BinOp) : keepsBefore prog op a b = pure false := by
  simp [keepsBefore, scalarHeldCopy ha, scalarHeldCopy hb]

theorem scalarBoolLhsMisfit {prog : Program} {P : List (Name × Ty)} {a : Expr} (ha : opArg prog P a = true)
    (op : BinOp) (b : Expr) : boolLhsMisfit prog op a b = pure none := by
  cases a <;> first | rfl | simp [opArg, opExpr] at ha

theorem scalarBoolRhsMisfit {prog : Program} {P : List (Name × Ty)} {b : Expr} (hb : opArg prog P b = true)
    (op : BinOp) (a : Expr) : boolRhsMisfit prog op a b = pure none := by
  cases b <;> first | rfl | simp [opArg, opExpr] at hb

end ScalarCheck
end MojoGrimoire.Soundness
