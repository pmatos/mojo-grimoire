import MojoGrimoireProofs.Check.ElaborationFrame
import MojoGrimoireProofs.Check.ElaborationTypeRead

/-!
A conditional and a loop keep the record of a variable that their test and
blocks keep. Joining two states that agree on a variable keeps it, since
joining a record with itself changes nothing. The drops proof of #34 step 5
(`34-5d-drops`) and #35 step 3 use these facts as they are.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- Adding uninitialized paths that the list already covers changes nothing. -/
theorem joinUninit_of_subset (parts remaining : List Path) (subset : remaining ⊆ parts) :
    joinUninit parts remaining = parts := by
  induction remaining with
  | nil => rfl
  | cons p rest ih =>
    have covered : parts.any (·.isPrefixOf p) = true := List.any_eq_true.mpr
      ⟨p, subset (.head _), List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)⟩
    have same : uninitialize parts p = parts := by simp [uninitialize, covered]
    change joinUninit (uninitialize parts p) rest = parts
    rw [same]
    exact ih (fun _ mem => subset (.tail _ mem))

/-- Joining a record with itself gives the record. -/
theorem joinMay_self (v : VarState) : joinMay v v = v := by
  cases v
  simp [joinMay, union, joinUninit_of_subset _ _ (fun _ h => h)]

/-- Merging two lists of records aligned by name, with a merge that keeps
the first name and is the identity on equal records, keeps the first
record of a name on which the lists agree. -/
theorem find_zip_same {left right : List VarState} {x : Name}
    {merge : VarState → VarState → VarState}
    (aligned : left.map VarState.name = right.map VarState.name)
    (keepName : ∀ a b, (merge a b).name = a.name)
    (identity : ∀ a, merge a a = a)
    (same : left.find? (·.name == x) = right.find? (·.name == x)) :
    (left.zipWith merge right).find? (·.name == x) = left.find? (·.name == x) := by
  induction left generalizing right with
  | nil => rfl
  | cons a rest ih =>
    cases right with
    | nil => cases aligned
    | cons b tail =>
      obtain ⟨head, remainder⟩ := List.cons.inj aligned
      by_cases named : a.name = x
      · have equal : a = b := by simpa [← head, named] using same
        subst b
        simp [identity, named]
      · rw [List.zipWith_cons_cons]
        simpa [keepName, named] using ih remainder (by simpa [← head, named] using same)

/-- A join keeps the visible record when its inputs agree on that record
and their lists of variables line up by name, and one of them is in no
handler that no error reaches. -/
theorem joinStates_keeps_visible {a b : State} {x : Name}
    (aligned : a.vars.map VarState.name = b.vars.map VarState.name)
    (reached : (a.phantom && b.phantom) = false)
    (same : visible x a = visible x b) : visible x (joinStates a b) = visible x a := by
  unfold joinStates
  rw [reached]
  simp only [Bool.false_eq_true, ite_false]
  split
  · exact same.symm
  split
  · rfl
  refine find_zip_same (merge := fun v w => {joinMay v w with
    uninit := joinUninit v.uninit w.uninit}) aligned (fun _ _ => rfl) ?_ same
  intro v
  simp [joinMay_self, joinUninit_of_subset _ _ (fun _ h => h)]

/-- Joining a state's records with records aligned by name that agree on a
variable keeps that variable's record. -/
theorem visible_joinMay {a b : State} {x : Name}
    (aligned : a.vars.map VarState.name = b.vars.map VarState.name)
    (same : visible x a = visible x b) :
    visible x {a with vars := a.vars.zipWith joinMay b.vars} = visible x a :=
  find_zip_same aligned (fun _ _ => rfl) joinMay_self same

/-- The check of what a loop's body leaves reads the state. -/
theorem checkLoop_readonly (before after : State) : ReadOnly (checkLoop before after) := by
  unfold checkLoop flowCheck flowCheckAt
  refine Preserves.get.bind fun _ => ?_
  split
  · split
    · exact Preserves.bind (Preserves.loop _ _ _ fun _ _ _ => by
        dsimp only
        split
        · exact (Preserves.throw _).bind fun _ => Preserves.pure _
        · exact Preserves.pure _) fun _ => Preserves.pure _
    · exact Preserves.pure _
  · exact Preserves.pure _

end MojoGrimoire.Check.Untouched
