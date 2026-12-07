import MojoGrimoire.Check.RefFacts

/-!
Reads of a variable bound with `ref` to an `Int` or a `Bool`, as the
checker checks them. A read gives the variable's type and changes nothing,
whether it is by reference or a copy, since an `Int` and a `Bool` are
implicitly copyable. Where the checker validates ownership, it also finds
the reference still valid and each of its origins initialized
(`readAlias_ok`).
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- A read of a variable in scope gives the variable's declared type and
changes nothing. -/
theorem readVar_ty {prog : Program} {s out : State} {x : Name} {v : VarState} {t : Ty}
    (found : s.vars.find? (·.name == x) = some v) (ok : (readPlace prog (.var x)).run s = .ok (t, out)) :
    t = v.ty ∧ out = s := by
  have same : out = s := read_readonly prog (.var x) s out t ok
  subst same
  unfold readPlace at ok
  obtain ⟨t', st, ty, rest⟩ := bind_success ok
  have same : st = out := type_readonly prog (.var x) out st t' ty
  subst same
  have look : (placeTy prog (.var x)).run st = .ok (v.ty, st) := by
    rw [placeTy, bind_value (lookup_visible x st v found)]
    rfl
  rw [look] at ty
  cases ty
  obtain ⟨u, st', _, last⟩ := bind_success rest
  have get (q : State) : (MonadState.get : CheckM State).run q = .ok (q, q) := rfl
  have tail {α : Type} (k : CheckM α) (r : Ty) (o q : State)
      (h : (do let _ ← k; pure v.ty : CheckM Ty).run q = .ok (r, o)) : r = v.ty := by
    obtain ⟨_, _, _, h⟩ := bind_success h
    cases h
    rfl
  cases access : u.access with
  | alias os m sub tmp =>
    simp only [access] at last
    rw [bind_value (get st')] at last
    split at last
    · obtain ⟨_, _, _, h⟩ := bind_success last
      exact ⟨tail _ _ _ _ h, rfl⟩
    · exact ⟨tail _ _ _ _ last, rfl⟩
  | _ => simp only [access] at last; exact ⟨tail _ _ _ _ last, rfl⟩

/-- A copy of an `Int` or a `Bool` is never rejected and changes nothing. -/
theorem implicit_scalar (prog : Program) {t : Ty} (scalar : t = .int ∨ t = .bool) (s : State) :
    (requireImplicitCopy prog t).run s = .ok ((), s) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  unfold requireImplicitCopy
  rw [bind_value get]
  rcases scalar with rfl | rfl <;> simp [copyingOf] <;> rfl

/-- A read that the checker accepts of a variable bound with `ref`, of type
`Int` or `Bool`, by reference or as a copy, gives the variable's type and
changes nothing. Where the checker validates ownership, the reference is
still valid and each of its origins initialized. -/
theorem checkedAliasVar {prog : Program} {s s' : State} {x : Name} {v : VarState} {asRef : Bool} {t : Ty}
    {os : List Place} {m sub tmp : Bool} (found : s.vars.find? (·.name == x) = some v)
    (access : v.access = .alias os m sub tmp) (scalar : v.ty = .int ∨ v.ty = .bool)
    (check : (checkExprAs prog asRef (.place (.var x))).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ (s.live = true → s.phase = .flow →
      s.stale.contains v.name = false ∧ s.interior.contains v.name = false ∧
      ∀ o ∈ os, ∃ w, s.vars.find? (·.name == (splitPlace o).1) = some w ∧
        initialized w.uninit (splitPlace o).2 = true) := by
  have named : v.name = x := by simpa using List.find?_some found
  have valid (u : Ty) (mid : State) (read : (readPlace prog (.var x)).run s = .ok (u, mid)) :
      s.live = true → s.phase = .flow →
      s.stale.contains v.name = false ∧ s.interior.contains v.name = false ∧
      ∀ o ∈ os, ∃ w, s.vars.find? (·.name == (splitPlace o).1) = some w ∧
        initialized w.uninit (splitPlace o).2 = true :=
    fun live flow => readAlias_ok read (by simpa [splitPlace] using found) access live flow
  simp only [checkExprAs, field_indices prog (.var x) (.root x), pure_bind, usePlace] at check
  cases asRef with
  | true =>
    obtain ⟨rfl, rfl⟩ := readVar_ty found check
    exact ⟨rfl, rfl, valid _ _ check⟩
  | false =>
    change (copyPlace prog (.var x)).run s = _ at check
    unfold copyPlace at check
    obtain ⟨u, mid, read, rest⟩ := bind_success check
    obtain ⟨rfl, rfl⟩ := readVar_ty found read
    rw [bind_value (implicit_scalar prog scalar mid)] at rest
    cases rest
    exact ⟨rfl, rfl, valid _ _ read⟩

end MojoGrimoire.Check.RefFacts
