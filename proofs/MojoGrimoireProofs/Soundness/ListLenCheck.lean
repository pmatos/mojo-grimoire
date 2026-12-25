import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping

/-!
Checking the standard library's `len` of a list variable. The check reads
the variable by reference, which needs it initialized where the checker
validates ownership, and a list fits `len`: the call is an `Int`, and the
state is unchanged.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Checking the standard library's `len` of a scalar expression, or of a
variable, that `reading` checks reads the state, and succeeds only when
the type that `reading` gives fits `len` (`lenMisfit`). -/
theorem lenCallReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {e : Expr} {Q : Ty → Prop}
    (h : opArg prog P e = true) (typing : CheckM Unit) {reading : CheckM Ty}
    (read : CheckReads reading s Q) (plain : ∀ u, Q u → lenMisfit u = none → Check.reachesNothing u = true) :
    CheckReads (lenCall prog [e] typing reading) s
      (fun t => t = .int ∧ ∃ u, Q u ∧ lenMisfit u = none) := by
  unfold lenCall
  dsimp only
  apply CheckReads.bind (ScalarCheck.operandTyReads h)
  intro _ _
  apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
  intro _ _
  apply CheckReads.bind read
  intro u given
  cases misfit : lenMisfit u with
  | some err => exact CheckReads.fail _
  | none =>
    simp only
    refine CheckReads.bind (CheckReads.deadValue prog s e ?_ ?_) fun _ _ => ?_
    · rintro p m args rfl; simp [opArg, opExpr] at h
    · rintro e' pre early post rfl; simp [opArg, opExpr] at h
    · rw [Check.reachThrough_plain prog (plain u given misfit), pure_bind]
      exact CheckReads.pure _ ⟨rfl, u, given, misfit⟩

/-- Reading a list variable by reference reads the state, and gives its
type, and its initialization where the checker validates ownership. -/
theorem listVarReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} (mode : ScalarMode s)
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) :
    CheckReads (checkExprAs prog true (.place (.var x))) s
      (fun t => t = v.ty ∧ (Strict s → initialized v.uninit [] = true)) := by
  intro c t s' ok
  rw [Check.checkExprAs_placeRef, ScalarCheck.indicesOf_var, pure_bind] at ok
  obtain ⟨rfl, rfl, init⟩ := readPlaceAs (s := {s with changes := c}) (mode.changes c) found access ok
  exact ⟨rfl, rfl, init⟩

/-- In a program that declares neither a struct nor a function named
`len`, checking the standard library's `len` of a list variable reads the
state, and types the call `Int`. -/
theorem lenListReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (mode : ScalarMode s) (free : structFree prog "len" = true) (builtin : findCallee prog "len" = none)
    (unbound : s.vars.find? (·.name == "len") = none) (found : s.vars.find? (·.name == x) = some v)
    (access : ScalarAccess v.access) (list : v.ty = .list u) (plain : holdsPointer u = false) :
    CheckReads (lenCall prog [.place (.var x)] (typeArgs prog [.place (.var x)])
      (checkExprAs prog true (.place (.var x)))) s
      (ScalarTypedAs prog (Strict s) s.vars (.call "len" [.place (.var x)])) := by
  refine (lenCallReads (P := []) (by simp [opArg, opExpr]) _ (listVarReads mode found access)
    fun _ typed _ => by rw [typed.1, list]; simp [Check.reachesNothing, holdsPointer, plain]).weaken ?_
  rintro _ ⟨rfl, _, ⟨-, init⟩, -⟩
  exact .lenList free builtin unbound found access list init

end MojoGrimoire.Soundness
