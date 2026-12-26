import MojoGrimoireProofs.Check.ElaborationTypeAlias
import MojoGrimoireProofs.Check.StateReads

/-!
What `ref r = p` and later reads of `r` ask of a place `p`: how the place
splits, what it resolves to through the variables, and which lookups change
nothing. `Check/RefFacts.lean` builds the facts about the binding on them.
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
    ty = t ∧ out = s ∧ os = resolvePlace s.vars p ∧ m = refAccess s.vars p Access.canChange := by
  unfold refOfPlace at ok
  simp only [StateT.run] at ok
  split at ok
  · cases ok
  · cases ok
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A read of a place, and the reference it gives, read the variables in
scope and change nothing: the place's type and its origins are what the
place gives, and the state stays where it was. -/
theorem readPlace_refOfPlace {prog : Program} {fn : Name} {p : Place} {expected : Option Ty}
    {s out : State} {t : Ty} {os : List Place} {m : Bool}
    (ok : ((do let ty ← readPlace prog p; refOfPlace prog fn p ty expected)).run s
      = .ok ((t, os, m), out)) :
    (readPlace prog p).run s = .ok (t, out) ∧ out = s ∧ os = resolvePlace s.vars p := by
  have step : ((readPlace prog p >>= fun ty => refOfPlace prog fn p ty expected)).run s
      = .ok ((t, os, m), out) := ok
  rw [StateT.run_bind] at step
  cases read : (readPlace prog p).run s with
  | error err => rw [read] at step; cases step
  | ok pair =>
    obtain ⟨ty, st⟩ := pair
    simp only [read] at step
    obtain ⟨same, state, origins, -⟩ := refOfPlace_ok step
    have kept : st = s := read_readonly prog p s st ty read
    cases same
    subst out
    exact ⟨rfl, kept, kept ▸ origins⟩

/-- Locating a place and taking the reference it gives reads the variables
in scope and changes nothing: the place's type and the places it may be
are what locating the place gives, and the state stays where it was. -/
theorem locatePlace_refOfPlace {prog : Program} {fn : Name} {p : Place} {expected : Option Ty}
    {s out : State} {t : Ty} {os : List Place} {m : Bool}
    (ok : ((do let ty ← locatePlace prog p; refOfPlace prog fn p ty expected)).run s
      = .ok ((t, os, m), out)) :
    (locatePlace prog p).run s = .ok (t, out) ∧ out = s ∧ os = resolvePlace s.vars p := by
  have step : ((locatePlace prog p >>= fun ty => refOfPlace prog fn p ty expected)).run s
      = .ok ((t, os, m), out) := ok
  rw [StateT.run_bind] at step
  cases loc : (locatePlace prog p).run s with
  | error err => rw [loc] at step; cases step
  | ok pair =>
    obtain ⟨ty, st⟩ := pair
    simp only [loc] at step
    obtain ⟨same, state, origins, -⟩ := refOfPlace_ok step
    have kept : st = s := locate_readonly prog p s st ty loc
    cases same
    subst out
    exact ⟨rfl, kept, kept ▸ origins⟩

/-- Reading the container of a place's outermost subscript changes nothing. -/
theorem readOuterIndexBase_readonly (prog : Program) (p : Place) :
    ReadOnly (readOuterIndexBase prog p) := by
  match p with
  | .var _ => exact Preserves.pure _
  | .field q _ => exact readOuterIndexBase_readonly prog q
  | .index q _ => exact (read_readonly prog q).bind fun _ => Preserves.pure _
  | .transferred _ => exact Preserves.pure _
  | .deref .. => exact Preserves.pure _
termination_by p

/-- Following the subscripts of a place changes nothing. -/
theorem rangeIndexBase_readonly (prog : Program) (p : Place) : ReadOnly (rangeIndexBase.indexed prog p) := by
  match p with
  | .var _ | .field .. | .deref .. =>
    unfold rangeIndexBase.indexed
    exact (type_readonly prog _).bind fun _ => Preserves.pure _
  | .transferred q =>
    unfold rangeIndexBase.indexed
    exact rangeIndexBase_readonly prog q
  | .index q _ =>
    unfold rangeIndexBase.indexed
    exact (rangeIndexBase_readonly prog q).bind fun _ => (Preserves.lift _).bind fun _ => Preserves.pure _
termination_by p

/-- Finding the range that a place indexes, if any, changes nothing. -/
theorem rangeIndexed_readonly (prog : Program) (p : Place) : ReadOnly (rangeIndexed prog p) := by
  unfold rangeIndexed
  refine Preserves.bind ?_ fun _ => Preserves.pure _
  unfold rangeIndexBase
  cases p <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  case index q i | transferred q =>
    exact readonly_try ((rangeIndexBase_readonly prog _).bind fun _ => Preserves.pure _) fun _ => Preserves.pure _
  all_goals exact Preserves.pure _

/-- Naming the places and the shapes that a reference to a place takes over
changes nothing. -/
theorem refShapes_readonly (prog : Program) (p : Place) : ReadOnly (refShapes prog (.place p)) := by
  unfold refShapes
  dsimp only
  have places : ReadOnly (originPlaces prog (.place p)) := by
    unfold originPlaces
    exact (intElemBool_preserves prog p).bind fun b => by cases b <;> exact Preserves.pure _
  apply places.bind; intro ps
  refine Preserves.bind (Preserves.loop _ _ _ fun q _ _ => ?_) fun _ => Preserves.pure _
  have shapes (p : Place) : ReadOnly (placeShapesOr prog p) := by
    refine readonly_try ?_ fun _ => Preserves.pure _
    unfold placeShapes
    apply (shape_readonly prog p).bind; intro ⟨_, steps⟩
    apply Preserves.get.bind; intro st
    dsimp only
    split <;> exact Preserves.pure _
  split
  · exact (readonly_try (CallInput.type_readonly prog _) fun _ => Preserves.pure _).bind fun _ =>
      (Preserves.pure _).bind fun _ => (shapes _).bind fun _ => Preserves.pure _
  · exact (Preserves.pure _).bind fun _ => (shapes _).bind fun _ => Preserves.pure _

/-- Reading a place's subscript container and locating the place, then
taking the reference it gives, locates the place and changes nothing. -/
theorem readBase_locatePlace_refOfPlace {prog : Program} {fn : Name} {p : Place}
    {expected : Option Ty} {s out : State} {t : Ty} {os : List Place} {m : Bool}
    (ok : ((do let _u ← readOuterIndexBase prog p; let ty ← locatePlace prog p; refOfPlace prog fn p ty expected)).run s = .ok ((t, os, m), out)) :
    (locatePlace prog p).run s = .ok (t, out) ∧ out = s ∧ os = resolvePlace s.vars p := by
  obtain ⟨_, mid, readbase, rest⟩ := bind_success ok
  have same : mid = s := readOuterIndexBase_readonly prog p s mid () readbase
  subst same
  exact locatePlace_refOfPlace rest

/-- Whether a place may point into a temporary is read from the state. -/
theorem tempOrigin_reads (prog : Program) (direct : Bool) (p : Place) : ReadOnly (tempOrigin prog direct (.place p)) := by
  unfold tempOrigin
  refine (throughTemp_readonly p).bind fun _ => ?_
  split
  · exact Preserves.pure _
  · refine (intElemBool_preserves prog p).bind fun _ => ?_
    split
    · split
      · exact Preserves.pure _
      · exact (rangeIndexed_readonly prog p).bind fun _ => Preserves.pure _
    · exact Preserves.pure _

end MojoGrimoire.Check.RefFacts
