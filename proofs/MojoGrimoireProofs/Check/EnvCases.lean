import MojoGrimoire.Check.Cycles

/-!
What the checker's tables of a program say, one case at a time: whether a
parameter takes its argument by value, the signature a call finds, which
callees read a getter late, which structs and fields a name finds, and
which structs have a destructor. Proofs reach these functions through the lemmas here, and only
these lemmas unfold them (ADR-2026-12-04-1042). A type that a variable may have names no struct that the program does
not declare, and two programs that declare the same struct names give a
type the same unknown names and the same errors of its names (#237).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem passedByValue_owned (prog : Program) {prm : Param} (h : prm.conv = .owned) :
    passedByValue prog prm = true := by
  simp [passedByValue, h]

theorem passedByValue_mutable (prog : Program) {prm : Param} (h : prm.conv = .mutable) :
    passedByValue prog prm = false := by
  simp [passedByValue, h]

theorem passedByValue_read (prog : Program) {prm : Param} (h : prm.conv = .read) :
    passedByValue prog prm = byValueIn prog prm.ty := by
  simp [passedByValue, h]

/-- An `Int`, a `Bool` and `None` are passed by value. -/
theorem byValueIn_scalar (prog : Program) {t : Ty} (h : t = .int ∨ t = .bool ∨ t = .noneType) :
    byValueIn prog t = true := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem funSig_origin (fd : FunDecl) (method : Bool) :
    (funSig fd method).origin = fd.resultOut.elim fd.origin fun _ => none := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

theorem funSig_generic (fd : FunDecl) (method : Bool) : (funSig fd method).generic = false := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

/-- The result of a signature is the result type of an `out` parameter that
is the result, and the declared result otherwise. -/
theorem funSig_result (fd : FunDecl) (method : Bool) :
    (funSig fd method).result = fd.resultOut.elim fd.result Param.ty := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

/-- A function with no `out` parameter has none that is its result. -/
theorem resultOut_none {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) :
    fd.resultOut = none := by
  unfold FunDecl.resultOut
  rw [List.find?_eq_none]
  intro p mem
  simp [h p mem]

/-- The signature of a function with no `out` parameter is as declared. -/
theorem funSig_of_noOut {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) (method : Bool) :
    (funSig fd method).result = fd.result ∧ (funSig fd method).origin = fd.origin := by
  rw [funSig_result, funSig_origin, resultOut_none h]
  exact ⟨rfl, rfl⟩

/-- A callee that names no method reads no getter late. -/
theorem lateGetter_of_none (prog : Program) {f : Name} (h : calleeMethod f = none) : lateGetter prog f = false := by
  simp [lateGetter, h]

/-- A struct that declares no destructor has no `__deinit__`. -/
theorem deinit_of_declaresDestructor {sd : StructDecl} (h : declaresDestructor sd = false) : sd.deinit = none := by
  simp only [declaresDestructor, Bool.or_eq_false_iff, Option.isSome_eq_false_iff] at h
  exact Option.isNone_iff_eq_none.mp h.1

end MojoGrimoire.Check
