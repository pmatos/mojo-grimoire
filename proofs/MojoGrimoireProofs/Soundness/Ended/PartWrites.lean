import MojoGrimoireProofs.Soundness.Ended.StructPlaces
import MojoGrimoireProofs.Soundness.Ended.Whole

/-!
What a write to a part of a struct leaves of its value and of what the check knows of its parts.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S : St} {h : Held} {env : Env} {q : Program}

/-- The fields on the way from the variable of a place to it. -/
def way : Place → List Name
  | .field p f => way p ++ [f]
  | _ => []

/-- The part of a struct that the fields `fs` lead to. -/
def Parts.at : Parts → List Name → Option Parts
  | t, [] => some t
  | t, f :: fs => (t.get f).bind (·.at fs)

/-- The parts once `k` changes those that the fields lead to. -/
def Parts.put : List Name → (Parts → Parts) → Parts → Parts
  | [], k => k
  | f :: fs, k => (·.set f (Parts.put fs k))

theorem at_append (f : Name) : ∀ (fs : List Name) (t : Parts), t.at (fs ++ [f]) = (t.at fs).bind (·.get f)
  | [], t => by simp only [List.nil_append, Parts.at, Option.bind_some]; cases t.get f <;> rfl
  | g :: fs, t => by
    simp only [List.cons_append, Parts.at]
    cases t.get g with
    | none => rfl
    | some a => exact at_append f fs a

theorem put_append (f : Name) (k : Parts → Parts) : ∀ fs : List Name, Parts.put (fs ++ [f]) k = Parts.put fs (·.set f k)
  | [] => rfl
  | g :: fs => by simp only [List.cons_append, Parts.put, put_append f k fs]

/-- The parts of a place are those that its fields lead to, a change of them is one of its variable. -/
theorem at_way : ∀ {p : Place} {t : Parts}, h.at p = some t → (∃ t₀, h.parts (root p) = some t₀ ∧ t₀.at (way p) = some t) ∧
    (∀ k, changeAt h p k = change (root p) (Parts.put (way p) k) h) ∧ steps p = (way p).map .field ∧ (splitPlace p).1 = root p
  | .var x, t, k => ⟨⟨t, k, rfl⟩, fun _ => rfl, rfl, rfl⟩
  | .field p f, t, k => by
    rw [Held.at] at k
    split at k
    · cases k
    obtain ⟨t₁, k, e⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨⟨t₀, k₀, a⟩, c, s, r⟩ := at_way k
    refine ⟨⟨t₀, k₀, by rw [way, at_append, a]; exact e⟩, fun k => ?_, by simp [steps, way, s], ?_⟩
    · rw [changeAt, c, way, put_append]; rfl
    · rw [root, ← r, splitPlace]; simp only; split <;> rfl
  | .index .., _, k | .transferred _, _, k | .deref .., _, k => by simp [Held.at] at k

/-- A struct has the fields that its parts name. -/
theorem Fits.others {f : Name} (w : Value) : ∀ {t : Parts} {s : Name} {gs : List (Name × Value)}, Fits t (.struct s gs) → t.has f = false →
    gs.map (fun (g, u) => if g == f then (g, w) else (g, u)) = gs
  | .leaf full, s, gs, fits, _ => by
    cases full
    · cases fits
    · simp [Fits, Kept, Flat] at fits
  | .done _, s, gs, fits, _ => by cases fits; rfl
  | .field g a r, s, gs, fits, no => by
    obtain ⟨s', u, fs, e, -, rest⟩ := fits
    cases e
    simp only [Parts.has, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at no
    rw [List.map_cons, Fits.others w rest no.2]
    simp [Ne.symm no.1]

/-- A write to a field of a struct. -/
theorem Fits.set_field {f : Name} {a : Parts} : ∀ {t : Parts} {v : Value}, Fits t v → t.get f = some a →
    ∃ s gs w, v = .struct s gs ∧ gs.lookup f = some w ∧ Fits a w ∧ ∀ (k : Parts → Parts) (w' : Value), Fits (k a) w' →
      Fits (t.set f k) (.struct s (gs.map fun (g, u) => if g == f then (g, w') else (g, u)))
  | .leaf _, _, _, k | .done _, _, _, k => by simp [Parts.get] at k
  | .field g b r, v, fits, k => by
    obtain ⟨s, w, fs, rfl, fw, rest⟩ := fits
    rw [Parts.get] at k
    split at k
    · rename_i e
      split at k
      · cases k
      rename_i no
      cases k
      have e := beq_iff_eq.mp e
      subst e
      refine ⟨s, _, w, rfl, by simp, fw, fun k w' fit => ?_⟩
      simp only [Parts.set, beq_self_eq_true, ite_true, List.map_cons]
      exact ⟨s, w', fs, by rw [rest.others w' (by simpa using no)], fit, rest⟩
    · rename_i e
      have e : (f == g) = false := by simpa using e
      have e' : (g == f) = false := by simpa using fun h : g = f => by simp [h] at e
      obtain ⟨s', gs, w₁, eq, look, fa, all⟩ := Fits.set_field rest k
      cases eq
      refine ⟨s, _, w₁, rfl, by rw [List.lookup_cons, e]; exact look, fa, fun k w' fit => ?_⟩
      simp only [Parts.set, e, Bool.false_eq_true, ite_false, List.map_cons, e']
      exact ⟨s, w, _, rfl, fw, all k w' fit⟩

/-- A write to the part of a value that fields lead to: the value is still a struct, whose parts have changed so. -/
theorem Fits.put {a : Parts} {w' : Value} {k : Parts → Parts} (fit : Fits (k a) w') : ∀ {fs : List Name} {t : Parts} {v : Value}, Fits t v → t.at fs = some a →
    ∃ v', v.set (fs.map .field) w' = some v' ∧ Fits (Parts.put fs k t) v' ∧ (fs ≠ [] → isStruct v' = true)
  | [], t, v, _, e => by cases e; exact ⟨w', by simp [Value.set_nil], fit, fun no => absurd rfl no⟩
  | f :: fs, t, v, fits, e => by
    obtain ⟨b, get, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨s, gs, w, rfl, look, fb, all⟩ := fits.set_field get
    obtain ⟨u, set, fu, -⟩ := Fits.put fit fb e
    refine ⟨_, ?_, all _ u fu, fun _ => rfl⟩
    simp only [List.map_cons, Value.set_field, look, set, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- A struct none of whose parts holds a value is empty. -/
theorem Fits.none : ∀ {t : Parts} {v : Value}, t.solid = true → (∀ s, t ≠ .done s) → Fits (t.all false) v → v.empty = true
  | .leaf _, v, _, _, fits => by cases fits; rfl
  | .done s, _, _, no, _ => absurd rfl (no s)
  | .field f a r, v, solid, _, fits => by
    obtain ⟨s, w, fs, rfl, fw, rest⟩ := fits
    have parts : (∀ s, a ≠ .done s) ∧ a.solid = true ∧ r.solid = true := by
      cases a with
      | done => simp [Parts.solid] at solid
      | _ => simp only [Parts.solid, Bool.and_eq_true] at solid; exact ⟨nofun, by first | exact solid.1 | rfl, by first | exact solid.2 | exact solid⟩
    have one := Fits.none parts.2.1 parts.1 fw
    simp only [Value.empty, List.isEmpty_cons, Bool.not_false, Bool.true_and, Value.emptyFields, one]
    cases r with
    | leaf b => cases rest
    | done => cases rest; rfl
    | field =>
      have := Fits.none parts.2.2 nofun rest
      simp only [Value.empty, Bool.and_eq_true] at this
      exact this.2

theorem sureInspect {S : St} {r : Ref} {v w : Value} (cell : S.store[r.loc]? = some v) (part : v.get r.path = some w) :
    Sure T (inspectRef r) S w S := by
  refine .ofStep fun D => ?_
  have state : (get : StepM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold inspectRef
  rw [runStepBind, state]
  simp only [St.at, cell, part]
  rfl

end MojoGrimoire.Soundness.Ended
