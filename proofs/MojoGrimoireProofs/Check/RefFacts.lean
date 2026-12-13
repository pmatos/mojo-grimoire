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
theorem resolvePlace_alias {vars : List VarState} {p : Place} {v : VarState} {os : List Place} {m sub tmp : Bool}
    (found : vars.find? (·.name == (splitPlace p).1) = some v) (access : v.access = .alias os m sub tmp) :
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
  ∀ x v os m sub tmp, vars.find? (·.name == x) = some v → v.access = .alias os m sub tmp →
    ∀ o ∈ os, ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias ..

/-- The places that `p` may be start from variables in scope that are no
references, when `p` starts from a variable in scope. -/
theorem Rooted.resolve {vars : List VarState} (rooted : Rooted vars) {p : Place} {v : VarState}
    (found : vars.find? (·.name == (splitPlace p).1) = some v) {o : Place} (mem : o ∈ resolvePlace vars p) :
    ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias .. := by
  cases access : v.access with
  | alias os m sub tmp =>
    rw [resolvePlace_alias found access] at mem
    obtain ⟨q, inOs, rfl⟩ := List.mem_map.mp mem
    rw [rebase_root]
    exact rooted _ _ os m sub tmp found access q inOs
  | _ =>
    rw [resolvePlace_plain fun w seen => by rw [found] at seen; cases seen; simp [access]] at mem
    cases List.mem_singleton.mp mem
    exact ⟨v, found, by simp [access]⟩

/-- Adding a variable of a fresh name keeps the references rooted, when its
own origins, if it is a reference, start from variables in scope that are
no references. -/
theorem Rooted.push {vars : List VarState} (rooted : Rooted vars) {v : VarState}
    (fresh : vars.find? (·.name == v.name) = none)
    (origins : ∀ os m sub tmp, v.access = .alias os m sub tmp → ∀ o ∈ os,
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
  intro x u os m sub tmp found access o mem
  by_cases here : (v.name == x) = true
  · simp only [List.find?_cons, here, Option.some.injEq] at found
    subst found
    obtain ⟨w, root, plain⟩ := origins os m sub tmp access o mem
    exact ⟨w, past root, plain⟩
  · simp only [List.find?_cons, here] at found
    obtain ⟨w, root, plain⟩ := rooted x u os m sub tmp found access o mem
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
    obtain ⟨same, state, origins⟩ := refOfPlace_ok step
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
    obtain ⟨same, state, origins⟩ := refOfPlace_ok step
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
termination_by p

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

/-- A `ref` to a place, accepted by the checker, points into the places
that the place may be, once its indices are checked; the place is located
there, which changes nothing; a bare or field place reads no value, while
the container of a subscript is read first. -/
theorem refTarget_place {prog : Program} {fn : Name} {s out : State} {p : Place} {t : Ty} {os : List Place}
    {m : Bool} (ok : (refTarget prog fn (.place p)).run s = .ok ((t, os, m), out)) :
    (checkIndices prog p).run s = .ok ((), out) ∧ (locatePlace prog p).run out = .ok (t, out) ∧
      os = resolvePlace out.vars p := by
  unfold refTarget at ok
  obtain ⟨int, st, probe, ok⟩ := bind_success ok
  obtain rfl : st = s := readonly_try ((shape_readonly prog p).bind fun _ => Preserves.pure _)
    (fun _ => Preserves.pure _) s st int probe
  cases int with
  | true =>
    simp only [ite_true] at ok
    obtain ⟨_, _, _, ok⟩ := bind_success ok
    obtain ⟨_, _, never, _⟩ := bind_success ok
    cases never
  | false =>
    simp only [Bool.false_eq_true, ite_false] at ok
    obtain ⟨_, mid, indices, ok⟩ := bind_success ok
    obtain ⟨read, state, origins⟩ := readBase_locatePlace_refOfPlace ok
    subst out
    exact ⟨indices, read, origins⟩

/-- A `ref` binding to a place that the checker accepts declares a fresh
name. From the state that the place's indices leave, it adds one variable,
wholly initialized, a reference whose origins are the places that the
place may be, and which may point into a temporary when the place is
reached through a reference that may or is an element of an `Int`. -/
theorem refPlace_ok {prog : Program} {sig : FunDecl} {s out : State} {x : Name} {p : Place}
    (ok : (checkSimple prog sig (.refDecl x (.place p))).run s = .ok ((), out)) :
    ∃ mid t m sub tmp, s.vars.any (·.name == x) = false ∧
      (checkIndices prog p).run s = .ok ((), mid) ∧
      (locatePlace prog p).run mid = .ok (t, mid) ∧
      (tempOrigin prog true (.place p)).run mid = .ok (tmp, mid) ∧
      out = { mid with vars := ⟨x, t, .alias (resolvePlace mid.vars p) m sub tmp,
        [], [], [], [], []⟩ :: mid.vars } := by
  have get (st : State) : (MonadState.get : CheckM State).run st = .ok (st, st) := rfl
  unfold checkSimple at ok
  rw [bind_value (get s)] at ok
  cases fresh : s.vars.any (·.name == x) with
  | true =>
    simp only [fresh, ite_true] at ok
    obtain ⟨_, _, never, -⟩ := bind_success ok
    exact absurd never (typedFirst_throw _ _ _ _ _)
  | false =>
    simp only [fresh, Bool.false_eq_true, ite_false] at ok
    obtain ⟨⟨t, os, m⟩, mid, target, ok⟩ := bind_success ok
    obtain ⟨indices, read, rfl⟩ := refTarget_place target
    obtain ⟨sub, mid', subs, rest⟩ := bind_success ok
    change Except.ok (ε := CheckError) (_, mid) = _ at subs
    cases subs
    obtain ⟨tmp, mid2, temp, last⟩ := bind_success rest
    have same : mid2 = mid := tempOrigin_place prog p mid mid2 tmp temp
    rw [same] at temp last
    cases last
    exact ⟨mid, t, m, _, tmp, rfl, indices, read, temp, rfl⟩

/-- A read that the checker accepts starts from a variable in scope. -/
theorem readPlace_root {prog : Program} {s out : State} {p : Place} {t : Ty}
    (ok : (readPlace prog p).run s = .ok (t, out)) :
    ∃ v, s.vars.find? (·.name == (splitPlace p).1) = some v := by
  unfold readPlace at ok
  obtain ⟨t', st, ty, rest⟩ := bind_success ok
  have same : st = s := type_readonly prog p s st t' ty
  subst same
  cases seen : st.vars.find? (·.name == (splitPlace p).1) with
  | some v => exact ⟨v, rfl⟩
  | none =>
    obtain ⟨_, _, look, _⟩ := bind_success rest
    obtain ⟨_, _, find, look⟩ := bind_success look
    change Except.ok (ε := CheckError) (st.vars.find? (·.name == (splitPlace p).1), st) = _ at find
    rw [seen] at find
    cases find
    cases look

/-- A place that the checker accepts as a reference target starts from a
variable in scope. -/
theorem locatePlace_root {prog : Program} {s out : State} {p : Place} {t : Ty}
    (ok : (locatePlace prog p).run s = .ok (t, out)) :
    ∃ v, s.vars.find? (·.name == (splitPlace p).1) = some v := by
  unfold locatePlace at ok
  obtain ⟨t', st, ty, rest⟩ := bind_success ok
  have same : st = s := type_readonly prog p s st t' ty
  subst same
  cases seen : st.vars.find? (·.name == (splitPlace p).1) with
  | some v => exact ⟨v, rfl⟩
  | none =>
    obtain ⟨_, _, look, _⟩ := bind_success rest
    obtain ⟨_, _, find, look⟩ := bind_success look
    change Except.ok (ε := CheckError) (st.vars.find? (·.name == (splitPlace p).1), st) = _ at find
    rw [seen] at find
    cases find
    cases look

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

/-- Where the checker validates ownership, a read that it accepts through
the reference `v` finds the reference still valid and the same place in
each of its origins initialized. -/
theorem readAlias_ok {prog : Program} {s out : State} {p : Place} {t : Ty} {v : VarState} {os : List Place}
    {m sub tmp : Bool} (ok : (readPlace prog p).run s = .ok (t, out))
    (found : s.vars.find? (·.name == (splitPlace p).1) = some v) (access : v.access = .alias os m sub tmp)
    (live : s.live = true) (flow : s.phase = .flow) :
    s.stale.contains v.name = false ∧ s.interior.contains v.name = false ∧
      ∀ o ∈ os.map (rebase · p), ∃ w, s.vars.find? (·.name == (splitPlace o).1) = some w ∧
        initialized w.uninit (splitPlace o).2 = true := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  unfold readPlace at ok
  obtain ⟨t', st, ty, rest⟩ := bind_success ok
  have same : st = s := type_readonly prog p s st t' ty
  subst same
  rw [bind_value (lookup_visible _ st v found)] at rest
  simp only [access] at rest
  rw [bind_value get] at rest
  cases bad : (st.stale.contains v.name || st.interior.contains v.name) with
  | true =>
    simp only [bad, ite_true] at rest
    obtain ⟨_, _, never, _⟩ := bind_success rest
    simp [flowThrow, flowThrowAt, flowCheckAt, live, flow] at never
    cases never
  | false =>
    simp only [bad, Bool.false_eq_true, ite_false] at rest
    obtain ⟨_, _, loop, _⟩ := bind_success rest
    obtain ⟨stale, interior⟩ := Bool.or_eq_false_iff.mp bad
    exact ⟨stale, interior, origins_ready live flow loop⟩

end MojoGrimoire.Check.RefFacts
