import MojoGrimoireProofs.Soundness.StructValue

/-!
A scalar overwrite keeps its type. In a struct cell the caller
specifies which paths may change. The empty list recovers the exact
frame of calls without mutable struct arguments. A confined run may
also clear or reassign a local, and add variables in fresh cells or
as aliases into cells of existing variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An absent value has every part, each absent. -/
theorem Value.get_uninit : ∀ q : List Step, Value.uninit.get q = some .uninit
  | [] => rfl
  | .field _ :: _ => rfl
  | .elem _ :: _ => rfl

/-- The part at a path that continues another is the part, at the rest of
the path, of the part the first leads to. -/
theorem Value.get_append : ∀ (v : Value) (p q : List Step), v.get (p ++ q) = (v.get p).bind (·.get q)
  | _, [], _ => rfl
  | v, .field f :: p, q => by
    cases v with
    | struct s fs =>
      cases h : fs.lookup f with
      | none => simp [Value.get, h]
      | some c => simp [Value.get, h, Value.get_append c p q]
    | uninit => simp [Value.get, Value.get_uninit]
    | int _ | intLit _ | bool _ | none | list _ => rfl
  | v, .elem i :: p, q => by
    cases v with
    | list es =>
      cases h : es[i]? with
      | none => simp [Value.get, h]
      | some c => simp [Value.get, h, Value.get_append c p q]
    | uninit => simp [Value.get, Value.get_uninit]
    | int _ | intLit _ | bool _ | none | struct _ _ => rfl

namespace OverwritesAt

variable {fields : List Ref} {env : Env} {old new : Array Value}

/-- Overwrites do not change lists. -/
theorem list (h : OverwritesAt fields env old new) {i : Nat}
    {es : List Value} (slot : old[i]? = some (.list es)) : new[i]? = some (.list es) := by
  rcases h.changes i (getElem?_eq_some_iff.mp slot).choose with same | ⟨_, ⟨_, _, _, prev, _, hw, _⟩ | change⟩
  · exact same.trans slot
  · cases prev.symm.trans slot
    cases hw
  · obtain ⟨_, _, _, prev, _⟩ := change.roots
    cases prev.symm.trans slot

end OverwritesAt

end MojoGrimoire.Soundness
