import MojoGrimoire.Check.RefReads
import MojoGrimoire.Check.StmtCases

/-!
What the checker requires and records when a variable `r` bound with `ref`
to a variable `y` is changed by an assignment `r = e`. `r` may be `y` only
(`resolvePlace_refVar`). The assignment is accepted only when the
reference may be changed through (`requireMutable_alias`). It records the
change on `y`, as a whole (`changePlace_refVar`), and then reads `r`, so
that, where the checker validates ownership, `r` is still valid and `y` is
initialized (`checkAssign_refVar`). When every reference in scope points
into whole variables (`VarOrigins`), as a reference to an `Int` or a `Bool`
variable does, the change invalidates no reference.

`y` is found initialized in the state that checking `e` leaves. The run
reads `y` before it evaluates `e` (`MojoGrimoire.Soundness.assignRef_eq`),
so `y` holds a value on entry wherever checking `e` leaves the variables as
they were. That is not proved here: the restated frame (`37-2-frame`) is
to prove it for the expressions of its fragment.

The restated frame of step 2 of #37 (`37-2-frame`), and then the proof of
references to `Int` and `Bool` (`RefFunctions`, the feature PR of that
step), use these facts. They admit no new program.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- The variables bound with `ref` among `vars` point into whole
variables: each of their origins is a variable. -/
def VarOrigins (vars : List VarState) : Prop :=
  ∀ v ∈ vars, ∀ os m sub tmp, v.access = .alias os m sub tmp → ∀ o ∈ os, ∃ z, o = .var z

/-- A variable bound with `ref` to the variable `y` may be `y` only. -/
theorem resolvePlace_refVar {vars : List VarState} {r y : Name} {v : VarState} {m sub tmp : Bool}
    (found : vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] m sub tmp) :
    resolvePlace vars (.var r) = [.var y] :=
  resolvePlace_alias (p := .var r) found access

/-- A loop whose every step yields the value it is given gives that value. -/
theorem forIn_keep {α β : Type} (xs : List α) (f : α → β → CheckM (ForInStep β))
    (skip : ∀ x ∈ xs, ∀ b, f x b = pure (.yield b)) (b : β) : forIn xs b f = pure b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, skip x (by simp), pure_bind]
    exact ih (fun y hy => skip y (by simp [hy])) b

/-- A change invalidates no reference into a whole variable. -/
theorem invalidatedBy_varOrigins (prog : Program) (m : Shape) {s : State} (whole : VarOrigins s.vars) :
    (invalidatedBy prog m).run s = .ok ([], s) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  unfold invalidatedBy
  rw [bind_value get]
  rw [forIn_keep s.vars _ (by
    intro v member acc
    cases access : v.access with
    | alias os mu sub tmp =>
      simp only
      rw [forIn_keep os _ (by
        intro o inOs acc'
        obtain ⟨z, rfl⟩ := whole v member os mu sub tmp access o inOs
        simp [shapeOf, invalidates])]
      rfl
    | _ => rfl)]
  rfl

/-- A change of a variable bound with `ref` to the variable `y` is recorded
on `y`, as a whole. When every reference in scope points into whole
variables, it invalidates none and changes nothing else. -/
theorem changePlace_refVar (prog : Program) {s : State} {r y : Name} {v : VarState} {m sub tmp : Bool}
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] m sub tmp)
    (whole : VarOrigins s.vars) :
    (changePlace prog (.var r)).run s = .ok ((), {s with changes := s.changes ++ [(y, [])]}) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  unfold changePlace recordChange
  rw [bind_value get, resolvePlace_refVar found access]
  simp only [List.forIn_cons, List.forIn_nil, shapeOf, pure_bind, bind_assoc]
  rw [bind_value (invalidatedBy_varOrigins prog (y, []) whole)]
  change Except.ok (ε := CheckError) ((), {s with stale := union s.stale [], changes := s.changes ++ [(y, [])]}) = _
  simp [union]

/-- Requiring that a variable bound with `ref` may be changed succeeds,
changing nothing, exactly when the reference may be changed through. -/
theorem requireMutable_alias {s : State} {r : Name} {v : VarState} {os : List Place} {m sub tmp : Bool}
    (fit : Fit) (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias os m sub tmp) :
    (requireMutable (.var r) fit).run s =
      if m then .ok ((), s) else .error (fit.misfit (CheckError.immutablePlace (.var r))) := by
  unfold requireMutable
  simp only [splitPlace]
  rw [bind_value (lookup_visible r s v found)]
  cases m <;> simp [access, Access.canChange, throughTransfer] <;> rfl

/-- Where the checker validates ownership, an accepted read of a variable
`r` bound with `ref` to the variable `y` finds `r` still valid and `y`
initialized. -/
theorem readAlias_refVar {prog : Program} {s out : State} {r y : Name} {v : VarState} {t : Ty}
    {m sub tmp : Bool} (read : (readPlace prog (.var r)).run s = .ok (t, out))
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] m sub tmp)
    (live : s.live = true) (flow : s.phase = .flow) :
    s.stale.contains r = false ∧ s.interior.contains r = false ∧
      ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true := by
  have name : v.name = r := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == r) found)
  obtain ⟨stale, interior, origins⟩ := readAlias_ok read found access live flow
  rw [name] at stale interior
  obtain ⟨w, seen, init⟩ := origins (.var y) (.head _)
  exact ⟨stale, interior, w, seen, init⟩

/-- The end of an accepted assignment through a variable bound with `ref`
to the variable `y`: the change is recorded on `y`, and then the reference
is read, under the invalidations `before` that held before the value. -/
theorem assignRef_end {prog : Program} {c out : State} {r y : Name} {v : VarState} {m sub tmp : Bool}
    {before : List Name} {other : VarState → CheckM Unit}
    (found : c.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] m sub tmp)
    (whole : VarOrigins c.vars)
    (ok : (do
      changePlace prog (.var r)
      let v ← lookup (splitPlace (.var r)).fst
      if (splitPlace.indexed (.var r) || v.access matches .alias ..) then
        let s1 ← get
        set { s1 with interior := before }
        let _ ← readPlace prog (.var r)
        set s1
        pure ()
      else other v).run c = .ok ((), out)) :
    out = {c with changes := c.changes ++ [(y, [])]} ∧
      (out.live = true → out.phase = .flow →
        out.stale.contains r = false ∧ before.contains r = false ∧
        ∃ w, out.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true) := by
  rw [bind_value (changePlace_refVar prog found access whole)] at ok
  rw [bind_value (lookup_visible (splitPlace (.var r)).fst {c with changes := c.changes ++ [(y, [])]} v found)] at ok
  simp only [access, splitPlace.indexed, Bool.or_true, ite_true] at ok
  have get' : (MonadState.get : CheckM State).run {c with changes := c.changes ++ [(y, [])]} =
      .ok ({c with changes := c.changes ++ [(y, [])]}, {c with changes := c.changes ++ [(y, [])]}) := rfl
  rw [bind_value get'] at ok
  obtain ⟨_, st, setting, ok⟩ := bind_success ok
  cases setting
  obtain ⟨t, st2, read, ok⟩ := bind_success ok
  have same := read_readonly prog (.var r) _ st2 t read
  subst same
  obtain ⟨_, st3, setting, ok⟩ := bind_success ok
  cases setting
  cases ok
  exact ⟨rfl, readAlias_refVar read found access⟩

/-- The check of the value `e` of an assignment to the variable `x`, once
the target is checked: against the type of `x`. -/
def assignValue (prog : Program) (x : Name) (e : Expr) : CheckM Unit :=
  if listUnknown e || (wrongIntLiteral e).isSome then do
    checkInitValue prog (← placeTy prog (.var x)) e (checkExprAs prog false e false (some (.var x)))
  else typedFirst (valueOwn prog e) <| copyLast do
    let t ← tryCatch (checkExprAs prog false e false (some (.var x))) fun err => do
      if err matches .implicitCopy _ && e matches .call .. | .method .. then
        expect (← placeTy prog (.var x)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
      throw err
    expect (← placeTy prog (.var x)) t

/-- An accepted assignment `r = e`, where `r` is bound with `ref` to the
variable `y`. -/
theorem checkAssign_refVar {prog : Program} {s out : State} {r y : Name} {v : VarState} {m sub tmp : Bool}
    {e : Expr} (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] m sub tmp)
    (ok : (checkAssign prog (.var r) e).run s = .ok ((), out)) :
    m = true ∧ ∃ mid c, (assignValue prog r e).run s = .ok ((), mid) ∧
      (checkConstructed prog (.var r) e).run mid = .ok ((), c) ∧
      (c.vars.find? (·.name == r) = some v → VarOrigins c.vars →
        out = {c with changes := c.changes ++ [(y, [])]} ∧
        (out.live = true → out.phase = .flow →
          out.stale.contains r = false ∧ s.interior.contains r = false ∧
          ∃ w, out.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true)) := by
  rw [checkAssign_eq] at ok
  have find : (findVar r).run s = .ok (some v, s) := by rw [findVar_run, found]
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  have marked : mark.run s = .ok (s.changes.length, s) := rfl
  cases hd : declarationTarget prog r <;>
    simp only [hd, ite_true, Bool.false_eq_true, ite_false] at ok
  all_goals
    try rw [bind_value find] at ok
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, rejectSubscriptTarget_var,
      rejectSetterOnly, valueSubscript, rejectBinarySelf_var, field_indices prog (.var r) (.root r),
      throughGetter, pure_bind] at ok
  all_goals
    rw [bind_value marked, bind_value get, bind_value (placeTy_found found)] at ok
    obtain ⟨_, s2, req, ok⟩ := bind_success ok
    rw [requireMutable_alias .call found access] at req
    cases m with
    | false => cases req
    | true =>
      cases req
      refine ⟨rfl, ?_⟩
      unfold assignValue
      split at ok
      · rename_i hc
        obtain ⟨t, s3, ty, ok⟩ := bind_success ok
        rw [placeTy_found found] at ty
        cases ty
        obtain ⟨_, mid, val, ok⟩ := bind_success ok
        obtain ⟨_, c, cons, ok⟩ := bind_success ok
        refine ⟨mid, c, ?_, cons, ?_⟩
        · simp only [hc, ite_true]
          rw [bind_value (placeTy_found found)]
          exact val
        · exact fun foundC whole => assignRef_end foundC access whole ok
      · rename_i hc
        obtain ⟨_, mid, val, ok⟩ := bind_success ok
        obtain ⟨_, c, cons, ok⟩ := bind_success ok
        refine ⟨mid, c, ?_, cons, ?_⟩
        · simp only [hc, Bool.false_eq_true, ite_false]
          exact val
        · exact fun foundC whole => assignRef_end foundC access whole ok

end MojoGrimoire.Check.RefFacts
