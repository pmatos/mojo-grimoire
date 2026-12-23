import MojoGrimoireProofs.Check.ElaborationTypeAlias

/-!
What the checker does with a `ref` binding to a place, and with a read
through a reference bound so.

A binding `ref x = p` that the checker accepts declares a fresh name `x`.
Its origins are the places that `p` may be (`resolvePlace`), which start
from variables that are no references, that is, no variables bound with
`ref`; a `ref` or `mut` parameter is not one. A reference through another one
takes over the other's origins (`Rooted`). Where the checker validates
ownership, a read through a reference needs it still valid and the place
it reads initialized in each of its origins.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- A field of a place starts from the same variable as the place. -/
theorem splitPlace_field (q : Place) (f : Name) : (splitPlace (.field q f)).1 = (splitPlace q).1 := by
  simp only [splitPlace]
  split <;> rfl

/-- An element of a place, and a place reached through `q^`, start from the
same variable as the place. -/
theorem splitPlace_index (q : Place) (i : Expr) : (splitPlace (.index q i)).1 = (splitPlace q).1 := rfl

theorem splitPlace_transferred (q : Place) : (splitPlace (.transferred q)).1 = (splitPlace q).1 := rfl

/-- Rebasing replaces the variable of a place by the origin, and keeps each
field, index and `q^` above it. -/
theorem rebase_var (o : Place) (x : Name) : rebase o (.var x) = o := rfl

theorem rebase_field (o q : Place) (f : Name) : rebase o (.field q f) = .field (rebase o q) f := rfl

theorem rebase_index (o q : Place) (i : Expr) : rebase o (.index q i) = .index (rebase o q) i := rfl

theorem rebase_transferred (o q : Place) : rebase o (.transferred q) = .transferred (rebase o q) := rfl

/-- A place reached through a reference may be the same place in each of
the reference's origins. -/
theorem resolvePlace_alias {vars : List VarState} {p : Place} {v : VarState} {os : List Place} {ss : List Shape} {m tmp : Bool}
    (found : vars.find? (·.name == (splitPlace p).1) = some v) (access : v.access = .alias os ss m tmp) :
    resolvePlace vars p = os.map (rebase · p) := by
  obtain ⟨name, ty, a, u, mv, h, t, ps⟩ := v
  simp only at access
  subst access
  simp [resolvePlace, found]

/-- A place whose variable is no reference may only be itself. -/
theorem resolvePlace_plain {vars : List VarState} {p : Place}
    (plain : ∀ v, vars.find? (·.name == (splitPlace p).1) = some v → ¬ v.access matches .alias ..) :
    resolvePlace vars p = [p] := by
  unfold resolvePlace
  split
  · rename_i found
    exact absurd rfl (plain _ found)
  · rfl

/-- The variables `vars` hold their references by origins that start from
variables in scope which are no references themselves. -/
def Rooted (vars : List VarState) : Prop :=
  ∀ x v os ss m tmp, vars.find? (·.name == x) = some v → v.access = .alias os ss m tmp →
    ∀ o ∈ os, ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias ..

/-- Adding a variable of a fresh name keeps the references rooted, when its
own origins, if it is a reference, start from variables in scope that are
no references. -/
theorem Rooted.push {vars : List VarState} (rooted : Rooted vars) {v : VarState}
    (fresh : vars.find? (·.name == v.name) = none)
    (origins : ∀ os ss m tmp, v.access = .alias os ss m tmp → ∀ o ∈ os,
      ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias ..) :
    Rooted (v :: vars) := by
  have past {y : Name} {w : VarState} (found : vars.find? (·.name == y) = some w) :
      (v :: vars).find? (·.name == y) = some w := by
    have ne : (v.name == y) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      rw [fresh] at found
      cases found
    simp [ne, found]
  intro x u os ss m tmp found access o mem
  by_cases here : (v.name == x) = true
  · simp only [List.find?_cons, here, Option.some.injEq] at found
    subst found
    obtain ⟨w, root, plain⟩ := origins os ss m tmp access o mem
    exact ⟨w, past root, plain⟩
  · simp only [List.find?_cons, here] at found
    obtain ⟨w, root, plain⟩ := rooted x u os ss m tmp found access o mem
    exact ⟨w, past root, plain⟩

/-- Typing an operand before a check that always fails never succeeds. -/
theorem typedFirst_throw (typing : CheckM Unit) (err : CheckError) (s out : State) (u : Unit) :
    (typedFirst typing (throw err)).run s ≠ .ok (u, out) := by
  intro ok
  change (if err.phase == .type then rejectAfter typing err else throw err : CheckM Unit).run s = _ at ok
  split at ok
  · obtain ⟨_, _, _, never⟩ := bind_success ok
    cases never
  · cases ok

/-- The reference that a read place gives reads the variables in scope,
changes nothing, and gives the place's type, its origins and its
mutability. -/
theorem refOfPlace_ok {prog : Program} {fn : Name} {p : Place} {t : Ty} {expected : Option Ty}
    {s out : State} {ty : Ty} {os : List Place} {m : Bool}
    (ok : (refOfPlace prog fn p t expected).run s = .ok ((ty, os, m), out)) :
    ty = t ∧ out = s ∧ os = resolvePlace s.vars p := by
  unfold refOfPlace at ok
  simp only [StateT.run] at ok
  split at ok
  · cases ok
  · cases ok
    exact ⟨rfl, rfl, rfl⟩

/-- Where the checker validates ownership, a loop over origins that
succeeds found each one's variable in scope and the origin initialized. -/
theorem origins_ready {s out : State} (live : s.live = true) (flow : s.phase = .flow) :
    ∀ {os : List Place}, (forIn os PUnit.unit originsStep : CheckM PUnit).run s = .ok (.unit, out) →
      ∀ o ∈ os, ∃ w, s.vars.find? (·.name == (splitPlace o).1) = some w ∧
        initialized w.uninit (splitPlace o).2 = true
  | [], _, o, mem => by simp at mem
  | q :: rest, ok, o, mem => by
    obtain ⟨w, seen⟩ := origin_presence (q :: rest) s out .unit ok q (.head _)
    rw [List.forIn_cons] at ok
    obtain ⟨step, mid, one, tail⟩ := bind_success ok
    unfold originsStep at one
    rw [bind_value (lookup_visible _ s w seen)] at one
    obtain ⟨_, after, checked, done⟩ := bind_success one
    have whole : initialized w.uninit (splitPlace q).2 = true := by
      cases ready : initialized w.uninit (splitPlace q).2 with
      | true => rfl
      | false =>
        simp [requireInit, ready, flowThrow, flowThrowAt, flowCheckAt, live, flow] at checked
        cases checked
    have same : after = s := init_readonly w q s after _ checked
    subst same
    cases done
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨w, seen, whole⟩
    · exact origins_ready live flow tail o mem

end MojoGrimoire.Check.RefFacts
