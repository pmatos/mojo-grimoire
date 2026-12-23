import MojoGrimoireProofs.Check.ElaborationDropRead
import MojoGrimoireProofs.Check.ElaborationTypeElem

/-!
A subscript, once its index is evaluated, in two quiet states of the same
shape (`TypeCleanup.Same`), the second at a wrapping of the subscripted
place. The places a reference may be, their shapes, and the references
that a change of them invalidates read only the declared types, access
modes and origins of the bindings, and the erased form of the place
(`stripPlace`), so the subscript records the same change in both states.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- Two lists whose elements are related by `R`, position by position. -/
inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Paired R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Paired R as bs → Paired R (a :: as) (b :: bs)

theorem Paired.same {α : Type} : (l : List α) → Paired Eq l l
  | [] => .nil
  | _ :: as => .cons rfl (Paired.same as)

theorem paired_map {α β : Type} (f : α → β) : (l1 l2 : List α) → l1.map f = l2.map f →
    Paired (fun a b => f a = f b) l1 l2
  | [], [], _ => .nil
  | _ :: as, _ :: bs, h => by
    simp only [List.map_cons,List.cons.injEq] at h
    exact .cons h.1 (paired_map f as bs h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- A loop whose body reads, in two states, elements related by `R`, and
gives the same value without changing either state. -/
theorem loop_reads {α β σ : Type} (R : α → β → Prop) (f : α → σ → CheckM (ForInStep σ))
    (g : β → σ → CheckM (ForInStep σ)) {s lowered : State}
    (step : ∀ a b, R a b → ∀ acc r mid, (f a acc).run s = .ok (r,mid) → mid = s ∧ (g b acc).run lowered = .ok (r,lowered)) :
    ∀ (l1 : List α) (l2 : List β), Paired R l1 l2 → ∀ acc r mid, (forIn l1 acc f).run s = .ok (r,mid) →
      mid = s ∧ (forIn l2 acc g).run lowered = .ok (r,lowered)
  | [], [], .nil, acc, r, mid, run => by
    simp only [List.forIn_nil] at run ⊢
    cases run; exact ⟨rfl,rfl⟩
  | a :: as, b :: bs, .cons rel rest, acc, r, mid, run => by
    rw [List.forIn_cons] at run ⊢
    obtain ⟨st,u,body,next⟩ := bind_success run
    obtain ⟨rfl,low⟩ := step a b rel acc st u body
    rw [bind_value low]
    cases st with
    | done x => cases next; exact ⟨rfl,rfl⟩
    | yield x => exact loop_reads R f g step as bs rest x r mid next

/-- `loop_reads`, followed by the same read-only continuation. -/
theorem loop_reads_bind {α β σ γ : Type} (R : α → β → Prop) (f : α → σ → CheckM (ForInStep σ))
    (g : β → σ → CheckM (ForInStep σ)) {k : σ → CheckM γ} {s lowered : State}
    (step : ∀ a b, R a b → ∀ acc r mid, (f a acc).run s = .ok (r,mid) → mid = s ∧ (g b acc).run lowered = .ok (r,lowered))
    (l1 : List α) (l2 : List β) (pairs : Paired R l1 l2) (acc : σ) {r : γ} {mid : State}
    (run : (forIn l1 acc f >>= k).run s = .ok (r,mid))
    (after : ∀ x y m, (k x).run s = .ok (y,m) → m = s ∧ (k x).run lowered = .ok (y,lowered)) :
    mid = s ∧ (forIn l2 acc g >>= k).run lowered = .ok (r,lowered) := by
  obtain ⟨x,u,loop,rest⟩ := bind_success run
  obtain ⟨rfl,low⟩ := loop_reads R f g step l1 l2 pairs acc x u loop
  rw [bind_value low]
  exact after x r mid rest

/-- `loop_reads` for one body in both states, its step given last. -/
theorem loop_reads_same {α σ : Type} {R : α → α → Prop} {f : α → σ → CheckM (ForInStep σ)} {s lowered : State}
    {l1 l2 : List α} (pairs : Paired R l1 l2) {acc r : σ} {mid : State} (run : (forIn l1 acc f).run s = .ok (r,mid))
    (step : ∀ a b, R a b → ∀ acc r mid, (f a acc).run s = .ok (r,mid) → mid = s ∧ (f b acc).run lowered = .ok (r,lowered)) :
    mid = s ∧ (forIn l2 acc f).run lowered = .ok (r,lowered) :=
  loop_reads R f f step l1 l2 pairs acc r mid run

/-- Changing the same fields other than the bindings of two states of the
same shape keeps them of the same shape. -/
theorem Same.modify {s lowered : State} (same : Same s lowered) (f : State → State)
    (keeps : ∀ st, (f st).vars = st.vars) (commutes : ∀ st vs, f {st with vars := vs} = {f st with vars := vs}) :
    Same (f s) (f lowered) := by
  refine ⟨by rw [keeps,keeps]; exact same.1,?_⟩
  rw [keeps]
  conv => lhs; rw [same.2]
  exact commutes s lowered.vars

end MojoGrimoire.Check.TypeCleanup
