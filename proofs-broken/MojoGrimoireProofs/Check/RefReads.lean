import MojoGrimoireProofs.Check.RefFacts
import MojoGrimoireProofs.Check.ElementRead

/-!
An accepted read of a variable bound with `ref` gives the variable's type
and leaves the validation state unchanged, whether it is by reference
or as a copy. Where the checker validates ownership, the reference is
still valid and each of its origins is initialized (`readAlias_ok`).
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- A read of a variable in scope gives the variable's declared type and
changes nothing. -/
theorem readVar_ty {prog : Program} {s out : State} {x : Name} {v : VarState} {t : Ty}
    (found : s.vars.find? (·.name == x) = some v) (ok : (readPlace prog (.var x)).run s = .ok (t, out)) :
    t = v.ty ∧ out = s := by
  have same : out = s := read_readonly prog (.var x) s out t ok
  rw [readPlace_eq, bind_value (placeTy_found found)] at ok
  obtain ⟨u, mid, _, last⟩ := bind_success ok
  have get (q : State) : (MonadState.get : CheckM State).run q = .ok (q, q) := rfl
  have tail {α : Type} (k : CheckM α) (r : Ty) (o q : State)
      (h : (do let _ ← k; pure v.ty : CheckM Ty).run q = .ok (r, o)) : r = v.ty := by
    obtain ⟨_, _, _, h⟩ := bind_success h
    cases h
    rfl
  cases access : u.access with
  | alias os ss m tmp =>
    simp only [access] at last
    rw [bind_value (get mid)] at last
    split at last
    · obtain ⟨_, _, _, h⟩ := bind_success last
      exact ⟨tail _ _ _ _ h, same⟩
    · exact ⟨tail _ _ _ _ last, same⟩
  | _ => simp only [access] at last; exact ⟨tail _ _ _ _ last, same⟩

/-- An accepted read of a variable bound with `ref`, by reference or as a
copy, gives its declared type and preserves the validation state. In
reachable code during flow checking, the reference is valid and each of
its origins is initialized. -/
theorem checkedAliasVar {prog : Program} {s s' : State} {x : Name} {v : VarState} {asRef : Bool} {t : Ty}
    {os : List Place} {ss : List Shape} {m tmp : Bool} (found : s.vars.find? (·.name == x) = some v)
    (access : v.access = .alias os ss m tmp)
    (check : (checkExprAs prog asRef (.place (.var x))).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ (s.live = true → s.phase = .flow →
      s.stale.contains v.name = false ∧ s.interior.contains v.name = false ∧
      ∀ o ∈ os, ∃ w, s.vars.find? (·.name == (splitPlace o).1) = some w ∧
        initialized w.uninit (splitPlace o).2 = true) := by
  have read : (readPlace prog (.var x)).run s = .ok (t, s') := by
    simp only [checkExprAs_place, field_indices prog (.var x) (.root x), pure_bind] at check
    cases asRef with
    | true => simpa only [usePlace_true] using check
    | false =>
      rw [usePlace_false, copyPlace_eq] at check
      obtain ⟨ty, mid, original, rest⟩ := bind_success check
      obtain ⟨copied, out, copy, returned⟩ := bind_success rest
      have same : out = mid := readonly_implicit prog ty mid out copied copy
      subst out
      cases returned
      exact original
  obtain ⟨ty, same⟩ := readVar_ty found read
  exact ⟨ty, same, fun live flow =>
    (List.map_id' os : os.map (rebase · (.var x)) = os) ▸
      readAlias_ok read (by simpa [splitPlace] using found) access live flow⟩

end MojoGrimoire.Check.RefFacts
