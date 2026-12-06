import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping

/-!
Checking the standard library's `len` of a list variable. The check reads
the variable by reference, which needs it initialized where the checker
validates ownership, and a list fits `len`: the call is an `Int`, and the
state is unchanged.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Reading a list variable by reference reads the state, and gives its
type, and its initialization where the checker validates ownership. -/
theorem listVarReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} (mode : ScalarMode s)
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) :
    CheckReads (checkExprAs prog true (.place (.var x))) s
      (fun t => t = v.ty ∧ (Strict s → initialized v.uninit [] = true)) := by
  intro c t s' ok
  simp only [checkExprAs, ScalarCheck.indicesOf_var, pure_bind, usePlace] at ok
  obtain ⟨rfl, rfl, init⟩ := readPlaceAs (s := {s with changes := c}) (mode.changes c) found access ok
  exact ⟨rfl, rfl, init⟩

/-- In a program with no structs that declares no function named `len`,
checking the standard library's `len` of an initialized list variable
reads the state, and types the call `Int`. -/
theorem lenListReads {prog : Program} {s : Check.State} {x : Name} {v : VarState} {u : Ty}
    (mode : ScalarMode s) (noStructs : prog.structs = []) (builtin : findCallee prog "len" = none)
    (unbound : s.vars.find? (·.name == "len") = none) (found : s.vars.find? (·.name == x) = some v)
    (access : ScalarAccess v.access) (list : v.ty = .list u) :
    CheckReads (lenCall prog [.place (.var x)] (typeArgs prog [.place (.var x)])
      (checkExprAs prog true (.place (.var x)))) s
      (ScalarTypedAs prog (Strict s) s.vars (.call "len" [.place (.var x)])) := by
  unfold lenCall
  dsimp only
  apply CheckReads.bind (ScalarCheck.operandTyReads (e := .place (.var x)) rfl)
  intro _ _
  apply CheckReads.bind (P := fun _ => True)
  · unfold rejectMisfit
    split
    · exact CheckReads.rejectAfter _ _
    · exact CheckReads.pure _ trivial
  · intro _ _
    apply CheckReads.bind (listVarReads mode found access)
    rintro t ⟨rfl, init⟩
    rw [list]
    exact CheckReads.pure _ (.lenList noStructs builtin unbound found list init)

end MojoGrimoire.Soundness
