import MojoGrimoireProofs.Check.ElaborationNamedCalls

/-!
Successful native actions and the storage fields that matter to an
ordinary call. A call may invalidate existing references and record
events without changing any binding, its phase or its reachability.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

theorem bind_success {α β} {act : CheckM α} {cont : α → CheckM β} {s out : State} {value : β}
    (h : (act >>= cont).run s = .ok (value,out)) :
    ∃ a mid, act.run s = .ok (a,mid) ∧ (cont a).run mid = .ok (value,out) := by
  rw [StateT.run_bind] at h
  cases eq : act.run s with
  | error err => rw [eq] at h; contradiction
  | ok pair => rcases pair with ⟨a,mid⟩; rw [eq] at h; exact ⟨a,mid,rfl,h⟩

/-- A successful action retains an observation of its incoming state. -/
def Preserves {α view : Type} (observe : State → view) (act : CheckM α) : Prop :=
  ∀ s out value, act.run s = .ok (value,out) → observe out = observe s

/-- A successful read or type probe leaves the entire state unchanged. -/
abbrev ReadOnly {α : Type} (act : CheckM α) := Preserves id act

/-- Mutable calls may change invalidation and instantiation records while
retaining all variable records, the phase and reachability. -/
def storage (s : State) := (s.vars,s.phase,s.live)

abbrev SameStorage {α : Type} (act : CheckM α) := Preserves storage act

theorem Preserves.pure {α view : Type} {observe : State → view} (a : α) : Preserves observe (pure a) := by
  intro s out b run; cases run; rfl

theorem Preserves.throw {α view : Type} {observe : State → view} (err : CheckError) : Preserves (α := α) observe (throw err) := by
  intro s out a run; cases run

theorem Preserves.bind {α β view : Type} {observe : State → view} {act : CheckM α} {cont : α → CheckM β}
    (first : Preserves observe act) (tail : ∀ a, Preserves observe (cont a)) : Preserves observe (act >>= cont) := by
  intro s out b h
  obtain ⟨a,mid,left,right⟩ := bind_success h
  exact (tail a mid out b right).trans (first s mid a left)

theorem Preserves.get {view : Type} {observe : State → view} : Preserves observe (get : CheckM State) := by
  intro s out a run; cases run; rfl

theorem Preserves.lift {α view : Type} {observe : State → view} (m : Except CheckError α) : Preserves observe (liftM m : CheckM α) := by
  intro s t x h; cases m <;> cases h; rfl

theorem Preserves.loop {α β view : Type} {observe : State → view} (xs : List α) (init : β) (body : α → β → CheckM (ForInStep β))
    (step : ∀ a ∈ xs, ∀ b, Preserves observe (body a b)) : Preserves observe (forIn xs init body) := by
  induction xs generalizing init with
  | nil => exact Preserves.pure _
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply (step a List.mem_cons_self init).bind
    intro next
    cases next with
    | done => exact Preserves.pure _
    | yield => exact ih _ (fun x h => step x (List.mem_cons_of_mem _ h))

theorem Preserves.observed {α view : Type} {observe : State → view} {act : CheckM α} (ro : ReadOnly act) : Preserves observe act :=
  fun s out a ok => congrArg observe (ro s out a ok)

end MojoGrimoire.Check.CallInput
