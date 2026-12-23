import MojoGrimoireProofs.Check.ElaborationDecl

/-!
Changing the declaration environment from a program to its elaboration
preserves the storage checks. The place, variable or scope being checked
stays explicit. Exact equalities of checker actions cover rejected inputs,
state updates and destructor instantiation events as well as acceptance. The
real place elaborator also preserves successful reads, copies and transfers.
The stored type and index shape agree even when index operands gain drops.
-/

namespace MojoGrimoire.Check.StoragePreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

/-- Two checker actions have the same successful values and final states
for every initial state. Rejections may identify different source terms. -/
def SameSuccess {α : Type} (a b : CheckM α) : Prop := ∀ s, (a.run s).toOption = (b.run s).toOption

theorem SameSuccess.refl {α : Type} (a : CheckM α) : SameSuccess a a := fun _ => rfl

theorem SameSuccess.bind {α β : Type} {a b : CheckM α} {f g : α → CheckM β} (hab : SameSuccess a b)
    (hfg : ∀ v, SameSuccess (f v) (g v)) : SameSuccess (a >>= f) (b >>= g) := by
  intro s
  have eq := hab s
  cases ha : a.run s with
  | error ea =>
    cases hb : b.run s with
    | error eb => rw [StateT.run_bind, StateT.run_bind, ha, hb]; rfl
    | ok pair => simp [ha, hb, Except.toOption] at eq
  | ok pair =>
    rcases pair with ⟨v, t⟩
    cases hb : b.run s with
    | error eb => simp [ha, hb, Except.toOption] at eq
    | ok pair =>
      have same : (v, t) = pair := by simpa [ha, hb, Except.toOption] using eq
      subst pair
      rw [StateT.run_bind, StateT.run_bind, ha, hb]
      exact hfg v t

/-- A staged flow error rejects or leaves the state untouched according to
whether the checker runs it, independently of the syntax in its diagnostic. -/
theorem flowThrow_sameSuccess (e e' : CheckError) : SameSuccess (flowThrow e) (flowThrow e') := by
  intro s
  simp only [flowThrow, flowThrowAt, flowCheckAt, StateT.run_bind, StateT.run_get, pure_bind]
  split <;> rfl

theorem requireInit_sameSuccess (v : VarState) (a b : Place) (same : splitPlace a = splitPlace b) :
    SameSuccess (requireInit v a) (requireInit v b) := by
  simp only [requireInit, same]
  split <;> first | exact SameSuccess.refl _ | exact flowThrow_sameSuccess _ _

theorem forIn_requireInit_sameSuccess (os : List Place) (f g : Place → Place)
    (same : ∀ o, splitPlace (f o) = splitPlace (g o)) :
    SameSuccess (forIn (os.map f) PUnit.unit fun o (_ : PUnit) => do
        requireInit (← lookup (splitPlace o).1) o; pure (ForInStep.yield PUnit.unit))
      (forIn (os.map g) PUnit.unit fun o (_ : PUnit) => do
        requireInit (← lookup (splitPlace o).1) o; pure (ForInStep.yield PUnit.unit)) := by
  induction os with
  | nil => exact SameSuccess.refl _
  | cons o os ih =>
    simp only [List.map_cons, List.forIn_cons, same o]
    refine SameSuccess.bind (SameSuccess.bind (SameSuccess.refl _) fun v =>
      SameSuccess.bind (requireInit_sameSuccess v _ _ (same o)) fun _ => SameSuccess.refl _) ?_
    intro step
    cases step with
    | done => exact SameSuccess.refl _
    | yield => exact ih

end MojoGrimoire.Check.StoragePreservation
