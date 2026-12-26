import MojoGrimoireProofs.Check.RefPlaceReads
import MojoGrimoireProofs.Check.ElaborationTypeAlias
import MojoGrimoireProofs.Check.StateReads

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

/-- A `ref` to a place, accepted by the checker, points into the places
that the place may be, once its indices are checked; the place is located
there, which changes nothing; a bare or field place reads no value, while
the container of a subscript is read first. The place starts from a
variable, not from what a call returns. -/
theorem refTarget_place {prog : Program} {fn : Name} {s out : State} {p : Place} {t : Ty} {os : List Place}
    {m : Bool} (rooted : valueRooted prog p = pure false)
    (ok : (refTarget prog fn (.place p)).run s = .ok ((t, os, m), out)) :
    (checkIndices prog p).run s = .ok ((), out) ∧ (locatePlace prog p).run out = .ok (t, out) ∧
      os = resolvePlace out.vars p ∧ m = refAccess out.vars p Access.canChange := by
  unfold refTarget at ok
  dsimp only at ok
  obtain ⟨int, s1, probe, ok1⟩ := bind_success ok
  clear ok
  have same : s1 = s := readonly_try ((shape_readonly prog p).bind fun _ => Preserves.pure _)
    (fun _ => Preserves.pure _) s s1 int probe
  subst same
  obtain ⟨range, s2, probe', ok2⟩ := bind_success ok1
  clear ok1
  have same : s2 = s1 := rangeIndexed_readonly prog p s1 s2 range probe'
  subst same
  clear probe probe'
  cases elem : (int || range) with
  | true =>
    simp only [elem, ite_true] at ok2
    obtain ⟨_, _, _, ok3⟩ := bind_success ok2
    obtain ⟨_, _, never, _⟩ := bind_success ok3
    cases never
  | false =>
    simp only [elem, Bool.false_eq_true, ite_false] at ok2
    obtain ⟨_, mid, indices, ok3⟩ := bind_success ok2
    obtain ⟨_, mid1, base, ok4⟩ := bind_success ok3
    clear ok2 ok3
    have same : mid1 = mid := readOuterIndexBase_readonly prog p mid mid1 _ base
    subst same
    obtain ⟨ty, mid2, read, ok5⟩ := bind_success ok4
    clear ok4
    have same : mid2 = mid1 := locate_readonly prog p mid1 mid2 ty read
    subst same
    split at ok5 <;> split at ok5
    all_goals first
      | (obtain ⟨_, _, never, _⟩ := bind_success ok5
         cases never; done)
      | (obtain ⟨⟨ty', os', m'⟩, mid3, place, last⟩ := bind_success ok5
         obtain ⟨rfl, rfl, rfl, rfl⟩ := refOfPlace_ok place
         rw [rooted] at last
         cases last
         exact ⟨indices, read, rfl, Bool.or_false _⟩)

/-- A `ref` binding to a place that the checker accepts declares a fresh
name. From the state that the place's indices leave, it adds one variable,
wholly initialized, a reference whose origins are the places that the
place may be, and which may point into a temporary when the place is
reached through a reference that may or is an element of an `Int`. -/
theorem refPlace_shapes {prog : Program} {sig : FunDecl} {s out : State} {x : Name} {p : Place}
    (rooted : valueRooted prog p = pure false) (still : startVisit prog x (.place p) = pure ()) (ok : (checkSimple prog sig (.refDecl x (.place p))).run s = .ok ((), out)) :
    ∃ mid t ss tmp, s.vars.any (·.name == x) = false ∧
      (checkIndices prog p).run s = .ok ((), mid) ∧
      (locatePlace prog p).run mid = .ok (t, mid) ∧
      (tempOrigin prog true (.place p)).run mid = .ok (tmp, mid) ∧
      (isView t = false → iteratesViews t = false → (refShapes prog (.place p)).run mid = .ok (ss, mid)) ∧
      out = { mid with vars := ⟨x, t, .alias (resolvePlace mid.vars p) ss
        (refAccess mid.vars p Access.canChange && !patternPart (.place p)) tmp,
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
    simp only [fresh, still, pure_bind, Bool.false_eq_true, ite_false] at ok
    replace ok : (do
        let (t, os, m) ← refTarget prog sig.name (.place p)
        if ← (pure (x.startsWith placeName) <&&> tempOrigin prog false (.place p)) then throw (.immutablePlace (.var x))
        bindReference prog x (.place p) t os (m && !patternPart (.place p)) : CheckM Unit).run s = .ok ((), out) := by
      split at ok
      · obtain ⟨r, mid, target, ok⟩ := bind_success ok
        rw [bind_value (catch_throws (fun e => by split <;> exact ⟨_, rfl⟩) target)]
        exact ok
      · exact ok
    obtain ⟨⟨t, os, m⟩, mid, target, ok⟩ := bind_success ok
    obtain ⟨indices, read, rfl, rfl⟩ := refTarget_place rooted target
    replace ok : (bindReference prog x (.place p) t (resolvePlace mid.vars p)
        (refAccess mid.vars p Access.canChange && !patternPart (.place p))).run mid = .ok ((), out) := by
      dsimp only at ok
      obtain ⟨b, mid1, asked, ok⟩ := bind_success ok
      have same : mid1 = mid := by
        cases named : x.startsWith placeName with
        | false => rw [named] at asked; cases asked; rfl
        | true => rw [named] at asked; exact tempOrigin_reads prog false p mid mid1 b asked
      subst same
      cases b with
      | true => obtain ⟨_, _, never, _⟩ := bind_success ok; cases never
      | false => exact ok
    unfold bindReference at ok
    obtain ⟨ss, mid1, shapes, ok1⟩ := bind_success ok
    clear ok
    have same : mid1 = mid := refShapes_readonly prog p mid mid1 ss shapes
    subst same
    obtain ⟨steps, mid2, shown, plain, rest⟩ : ∃ steps mid2, mid2 = mid1 ∧
        (isView t = false → iteratesViews t = false → steps = ss) ∧ (do
        let tmp ← tempOrigin prog true (.place p)
        let dead ← consumedTemp prog (.place p)
        modify fun s => { s with vars :=
                                    bindOrigins x t (resolvePlace mid1.vars p) steps
                                      (refAccess mid1.vars p Access.canChange && !patternPart (.place p)) tmp dead s.vars } : CheckM Unit).run mid2 =
          .ok ((), out) := by
      have added (steps : List Shape) (mid2 : State) (ok : (do
          let fixed ← match Expr.place p with
            | .place (.var y) => do pure (isView t && !((← findVar y).any (·.assignableView)))
            | _ => pure false
          let steps := if fixed then steps ++ [(x, [.part refPart])] else steps
          let tmp ← tempOrigin prog true (.place p)
          let dead ← consumedTemp prog (.place p)
          modify fun s => { s with vars :=
                                      bindOrigins x t (resolvePlace mid1.vars p) steps
                                        (refAccess mid1.vars p Access.canChange && !patternPart (.place p)) tmp dead s.vars } : CheckM Unit).run mid2 =
            .ok ((), out)) : ∃ more, (isView t = false → more = steps) ∧ (do
          let tmp ← tempOrigin prog true (.place p)
          let dead ← consumedTemp prog (.place p)
          modify fun s => { s with vars :=
                                      bindOrigins x t (resolvePlace mid1.vars p) more
                                        (refAccess mid1.vars p Access.canChange && !patternPart (.place p)) tmp dead s.vars } : CheckM Unit).run mid2 =
            .ok ((), out) := by
        dsimp only at ok
        split at ok
        · obtain ⟨_, _, found, ok⟩ := bind_success ok
          cases found
          simp only [pure_bind] at ok
          exact ⟨_, fun no => by simp [no], ok⟩
        · exact ⟨_, fun _ => rfl, ok⟩
      dsimp only at ok1
      split at ok1
      · obtain ⟨more, same, rest⟩ := added _ _ ok1
        exact ⟨more, _, rfl, fun no _ => same no, rest⟩
      split at ok1
      · next isv =>
        obtain ⟨steps, mid2, view, rest⟩ := bind_success ok1
        unfold viewShapes shownSteps at view
        cases view
        obtain ⟨more, -, rest⟩ := added _ _ rest
        exact ⟨more, _, rfl, fun no walk => absurd isv (by simp [no, walk, cutsText]), rest⟩
      · obtain ⟨more, same, rest⟩ := added _ _ ok1
        exact ⟨more, _, rfl, fun no _ => same no, rest⟩
    subst shown
    obtain ⟨tmp, mid3, temp, last⟩ := bind_success rest
    have same : mid3 = mid2 := tempOrigin_place prog p mid2 mid3 tmp temp
    rw [same] at temp last
    cases last
    exact ⟨_, t, steps, tmp, rfl, indices, read, temp, fun no walk => plain no walk ▸ shapes, rfl⟩

/-- The same, for what no later step asks of the origins' shapes. -/
theorem refPlace_ok {prog : Program} {sig : FunDecl} {s out : State} {x : Name} {p : Place}
    (rooted : valueRooted prog p = pure false) (still : startVisit prog x (.place p) = pure ()) (ok : (checkSimple prog sig (.refDecl x (.place p))).run s = .ok ((), out)) :
    ∃ mid t ss m tmp, s.vars.any (·.name == x) = false ∧
      (checkIndices prog p).run s = .ok ((), mid) ∧
      (locatePlace prog p).run mid = .ok (t, mid) ∧
      (tempOrigin prog true (.place p)).run mid = .ok (tmp, mid) ∧
      out = { mid with vars := ⟨x, t, .alias (resolvePlace mid.vars p) ss m tmp,
        [], [], [], [], []⟩ :: mid.vars } := by
  obtain ⟨mid, t, ss, tmp, fresh, indices, read, temp, -, out⟩ := refPlace_shapes rooted still ok
  exact ⟨mid, t, ss, _, tmp, fresh, indices, read, temp, out⟩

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
    obtain ⟨_, _, readable, _⟩ := bind_success rest
    unfold requireReadable at readable
    obtain ⟨w, _, look, _⟩ := bind_success (show (lookup _ >>= _ : CheckM Unit).run st = _ from readable)
    have found := (lookup_source _ _ _ w look).1
    change st.vars.find? _ = _ at found
    rw [seen] at found
    cases found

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
    obtain ⟨w, _, look, _⟩ := bind_success rest
    have found := (lookup_source _ _ _ w look).1
    change st.vars.find? _ = _ at found
    rw [seen] at found
    cases found

/-- What a requirement that a variable be initialized shows where the
checker validates ownership. -/
theorem requireInit_ok {s out : State} {w : VarState} {q : Place} (live : s.live = true) (flow : s.phase = .flow)
    (ok : (requireInit w q).run s = .ok ((), out)) : initialized w.uninit (splitPlace q).2 = true := by
  cases ready : initialized w.uninit (splitPlace q).2 with
  | true => rfl
  | false =>
    simp [requireInit, ready, flowThrow, flowThrowAt, flowCheckAt, live, flow] at ok
    cases ok

/-- One step of the loop over the origins of a reference: the part of the
origin with a type starts from a variable in scope, initialized there. -/
def readableStep (prog : Program) (o : Place) (_ : PUnit) : CheckM (ForInStep PUnit) := do
  let o ← typedPrefix prog o
  let target ← lookup (splitPlace o).1
  requireInit target o
  if let .iteratorArray sources := target.access then
    for source in sources do requireInit (← lookup (splitPlace source).1) source
  pure (.yield .unit)

/-- The step changes nothing. -/
theorem readableStep_readonly (prog : Program) (o : Place) : ReadOnly (readableStep prog o .unit) := by
  unfold readableStep
  apply (typedPrefix_readonly prog o).bind; intro o
  apply (readonly_lookup _).bind; intro w
  apply (init_readonly w o).bind; intro _
  split
  · refine Preserves.bind ?_ fun _ => Preserves.pure _
    apply Preserves.loop; intro o _ _
    exact (readonly_lookup _).bind fun w => (init_readonly w o).bind fun _ => Preserves.pure _
  · exact Preserves.pure _

/-- Where the checker validates ownership, a loop over origins that
succeeds found each one that is a whole variable in scope and initialized. -/
theorem origins_ready {prog : Program} {s out : State} (live : s.live = true) (flow : s.phase = .flow) :
    ∀ {os : List Place}, (forIn os PUnit.unit (readableStep prog) : CheckM PUnit).run s = .ok (.unit, out) →
      ∀ y, .var y ∈ os → ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true
  | [], _, y, mem => by simp at mem
  | q :: rest, ok, y, mem => by
    rw [List.forIn_cons] at ok
    obtain ⟨step, mid, one, tail⟩ := bind_success ok
    have same : mid = s := readableStep_readonly prog q s mid step one
    subst same
    unfold readableStep at one
    obtain ⟨part, mid1, pre, one⟩ := bind_success one
    have same : mid1 = mid := typedPrefix_readonly prog q mid mid1 part pre
    subst same
    obtain ⟨w, mid2, look, one⟩ := bind_success one
    obtain ⟨seen, same⟩ := lookup_source _ _ _ w look
    subst same
    obtain ⟨_, mid3, init, one⟩ := bind_success one
    have ready := requireInit_ok live flow init
    obtain rfl : step = .yield .unit := by
      split at one
      · obtain ⟨_, _, _, one⟩ := bind_success one
        cases one; rfl
      · cases one; rfl
    rcases List.mem_cons.mp mem with rfl | mem
    · have var : part = .var y := by
        rw [typedPrefix.eq_def] at pre
        change Except.tryCatch ((placeTy prog (.var y) >>= fun _ => pure (Place.var y)).run mid2) _ = _ at pre
        cases typed : (placeTy prog (.var y) >>= fun _ => pure (Place.var y)).run mid2 with
        | ok r =>
          obtain ⟨a, b⟩ := r
          obtain ⟨_, _, _, last⟩ := bind_success typed
          rw [typed] at pre
          cases last
          cases pre
          rfl
        | error e =>
          rw [typed] at pre
          cases pre
          rfl
      subst var
      exact ⟨w, seen, ready⟩
    · exact origins_ready live flow tail y mem

/-- Where the checker validates ownership, a read that it accepts through
the reference `v` finds the reference still valid, and each whole variable
that the place may be initialized. -/
theorem readAlias_ok {prog : Program} {s out : State} {p : Place} {t : Ty} {v : VarState} {os : List Place}
    {ss : List Shape} {m tmp : Bool} (ok : (readPlace prog p).run s = .ok (t, out))
    (found : s.vars.find? (·.name == (splitPlace p).1) = some v) (access : v.access = .alias os ss m tmp)
    (live : s.live = true) (flow : s.phase = .flow) :
    s.stale.contains v.name = false ∧
      ∀ y, .var y ∈ os.map (rebase · p) → ∃ w, s.vars.find? (·.name == y) = some w ∧
        initialized w.uninit [] = true := by
  have here (s : State) : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  unfold readPlace at ok
  obtain ⟨t', st, ty, rest⟩ := bind_success ok
  have same : st = s := type_readonly prog p s st t' ty
  subst same
  obtain ⟨_, mid, readable, _⟩ := bind_success rest
  unfold requireReadable at readable
  rw [bind_value (lookup_visible _ st v found)] at readable
  simp only [access] at readable
  have after : ((do
      let s ← (get : CheckM State)
      if s.stale.contains v.name then flowThrow (CheckError.invalidatedReference p)
      let _ ← forIn (os.map (rebase · p)) PUnit.unit (readableStep prog)
      pure () : CheckM Unit)).run st = .ok ((), mid) := by
    split at readable
    · obtain ⟨_, st', init, next⟩ := bind_success readable
      have same : st' = st := init_readonly _ _ _ _ _ init
      subst same
      exact next
    · exact readable
  rw [bind_value (here _)] at after
  cases bad : st.stale.contains v.name with
  | true =>
    simp only [bad, ite_true] at after
    obtain ⟨_, _, never, _⟩ := bind_success after
    simp [flowThrow, flowThrowAt, flowCheckAt, live, flow] at never
    cases never
  | false =>
    simp only [bad, Bool.false_eq_true, ite_false] at after
    obtain ⟨_, _, loop, _⟩ := bind_success after
    exact ⟨rfl, origins_ready live flow loop⟩

end MojoGrimoire.Check.RefFacts
