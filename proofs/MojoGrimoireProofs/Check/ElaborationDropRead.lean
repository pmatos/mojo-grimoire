import MojoGrimoireProofs.Check.ElaborationDropFrame
import MojoGrimoireProofs.Check.ElaborationStorage

/-!
Reading, copying and transferring a place, in two quiet states of the same
shape (`TypeCleanup.Same`), the second at a place equal to the first once
its releases are erased, as a wrapping is (`TypeCleanup.WrapsPlace`). Each of these reads only the place's type and
root, which erasing the releases keeps (`stripPlace`), and the declared
types and access modes of the bindings, so whatever the source gives, the
wrapping gives too, and a transfer changes only the record of its root.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem SameSuccess.ok {α : Type} {a b : CheckM α} (h : SameSuccess a b) {s out : State} {v : α}
    (ran : a.run s = .ok (v,out)) : b.run s = .ok (v,out) := by
  have eq := h s
  rw [ran] at eq
  cases hb : b.run s with
  | error e => rw [hb] at eq; cases eq
  | ok pair => rw [hb] at eq; cases eq; rfl

theorem use_readonly (p : Program) (asRef : Bool) (q : Place) : ReadOnly (usePlace p asRef q) := by
  cases asRef
  · exact (read_readonly p q).bind fun t => (readonly_implicit p t).bind fun _ => Preserves.pure t
  · exact read_readonly p q

theorem noOwn_readonly (q : Place) : ReadOnly (noOwnOrigin q) := by
  unfold noOwnOrigin
  split
  · exact Preserves.pure _
  · exact (readonly_lookup _).bind fun _ => Preserves.pure _

/-- Whether a place has no origin of its own reads only its root's access
mode. -/
theorem noOwn_lowered {s lowered : State} (same : Same s lowered) (q : Place) {b : Bool} {mid : State}
    (run : (noOwnOrigin q).run s = .ok (b,mid)) : mid = s ∧ (noOwnOrigin q).run lowered = .ok (b,lowered) := by
  unfold noOwnOrigin at run ⊢
  split at run
  · cases run
    exact ⟨rfl,rfl⟩
  split
  · next e => cases e
  obtain ⟨v,u,found,done⟩ := bind_success run
  obtain ⟨seen,rfl⟩ := lookup_source _ s u v found
  obtain ⟨w,look,_,access⟩ := same.fwd _ v seen
  change Except.ok _ = Except.ok _ at done
  cases done
  refine ⟨rfl,?_⟩
  show (lookup _ >>= _).run lowered = _
  rw [bind_value (lookup_visible _ lowered w look),access]
  rfl

/-- Replacing the record of the binding found for a name keeps the shape
when the new record keeps the name, the declared type and the access mode. -/
theorem set_lookup (x : Name) (f : VarState → VarState) (keys : ∀ v, bindingKey (f v) = bindingKey v)
    (s : State) (v : VarState) (seen : visible x s = some v) :
    ∃ out, Same s out ∧ (do let v ← lookup x; setVar (f v)).run s = .ok ((),out) := by
  have name : v.name = x := by
    change s.vars.find? (·.name == x) = some v at seen
    simpa using List.find?_some seen
  have k := keys v
  simp only [bindingKey,Prod.mk.injEq] at k
  refine ⟨{s with vars := setVar.go (f v) s.vars},set_found s v (f v) (name ▸ seen) k.1 k.2.1 k.2.2,?_⟩
  rw [bind_value (lookup_visible x s v seen)]
  rfl

theorem moved_lookup (p : Program) (q : Place) (s : State) (v : VarState) (seen : visible (splitPlace q).1 s = some v) :
    ∃ out, Same s out ∧ (markMoved p q).run s = .ok ((),out) := by
  unfold markMoved
  rcases hq : splitPlace q with ⟨x,path⟩
  rw [hq] at seen
  exact set_lookup x (fun v => movedPart p v path) (fun _ => rfl) s v seen

theorem moved_root (p : Program) (q : Place) (s mid : State) (run : (markMoved p q).run s = .ok ((),mid)) :
    ∃ v, visible (splitPlace q).1 s = some v := by
  unfold markMoved at run
  rcases hq : splitPlace q with ⟨x,path⟩
  rw [hq] at run
  obtain ⟨v,u,look,_⟩ := bind_success run
  exact ⟨v,(lookup_source x s u v look).1⟩

end MojoGrimoire.Check.TypeCleanup
