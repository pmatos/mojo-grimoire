import MojoGrimoireProofs.Check.ChangeRecords
import MojoGrimoireProofs.Check.RefReads
import MojoGrimoireProofs.Check.StmtCases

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
they were. `MojoGrimoire.Soundness.refAssign_entry` proves it under its
premises.

The proof of references to `Int` and `Bool` (`RefFunctions`, the feature
PR of step 2 of #37) is to use these facts. They admit no new program.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- Requiring that a variable bound with `ref` may be changed succeeds,
changing nothing, exactly when the reference may be changed through. -/
theorem requireMutable_alias {s : State} {r : Name} {v : VarState} {os : List Place} {ss : List Shape} {m tmp : Bool}
    (fit : Fit) (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias os ss m tmp) :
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
    {ss : List Shape} {m tmp : Bool} (read : (readPlace prog (.var r)).run s = .ok (t, out))
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp)
    (live : s.live = true) (flow : s.phase = .flow) :
    s.stale.contains r = false ∧
      ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true := by
  have name : v.name = r := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == r) found)
  obtain ⟨stale, origins⟩ := readAlias_ok read found access live flow
  rw [name] at stale
  exact ⟨stale, origins y (.head _)⟩

/-- The end of an accepted assignment through a variable bound with `ref`
to the variable `y`: the change is recorded on `y`, and then the reference
is read. -/
theorem assignRef_end {prog : Program} {c out : State} {r y : Name} {v : VarState} {ss : List Shape} {m tmp : Bool}
    {other : VarState → CheckM Unit}
    (found : c.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp)
    (whole : VarOrigins c.vars)
    (ok : (do
      changePlace prog (.var r)
      let v ← lookup (splitPlace (.var r)).fst
      if (splitPlace.indexed (.var r) || v.access matches .alias ..) then
        let s1 ← get
        let _ ← readPlace prog (.var r)
        set s1
        pure ()
      else other v).run c = .ok ((), out)) :
    out = {c with changes := c.changes.push (y, [])} ∧
      (out.live = true → out.phase = .flow →
        out.stale.contains r = false ∧
        ∃ w, out.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true) := by
  rw [bind_value (changePlace_refVar prog found access whole)] at ok
  rw [bind_value (lookup_visible (splitPlace (.var r)).fst {c with changes := c.changes.push (y, [])} v found)] at ok
  simp only [access, splitPlace.indexed, Bool.or_true, ite_true] at ok
  have get' : (MonadState.get : CheckM State).run {c with changes := c.changes.push (y, [])} =
      .ok ({c with changes := c.changes.push (y, [])}, {c with changes := c.changes.push (y, [])}) := rfl
  rw [bind_value get'] at ok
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
  else do
    convertLiteral prog (← placeTy prog (.var x)) e
    withStanding (standingLiteral e) <| typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch (checkExprAs prog false e false (some (.var x))) fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog (.var x)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      let wanted ← placeTy prog (.var x)
      unless wanted == t || converts t wanted do throw (misfitPointer wanted t)
      convertPointer prog wanted e

/-- An accepted assignment `r = e`, where `r` is bound with `ref` to the
variable `y` and is neither a view nor an iterator. -/
theorem checkAssign_refVar {prog : Program} {s out : State} {r y : Name} {v : VarState} {ss : List Shape} {m tmp : Bool}
    {e : Expr} (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp)
    (noView : isView v.ty = false) (noIter : isIterator v.ty = false)
    (ok : (checkAssign prog (.var r) e).run s = .ok ((), out)) :
    m = true ∧ ∃ mid c, (assignValue prog r e).run s = .ok ((), mid) ∧
      (checkConstructed prog (.var r) e).run mid = .ok ((), c) ∧
      (c.vars.find? (·.name == r) = some v → VarOrigins c.vars →
        out = {c with changes := c.changes.push (y, [])} ∧
        (out.live = true → out.phase = .flow →
          out.stale.contains r = false ∧
          ∃ w, out.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true)) := by
  rw [checkAssign_eq] at ok
  have find : (findVar r).run s = .ok (some v, s) := by rw [findVar_run, found]
  have marked : mark.run s = .ok (s.changes.length, s) := rfl
  have range : rangeIndexBase prog (.var r) = pure none := rfl
  have indices : bareIntElemIndices prog (.var r) = pure (.var r) := rfl
  cases hd : declarationTarget prog r <;>
    simp only [hd, ite_true, Bool.false_eq_true, ite_false] at ok
  all_goals
    try rw [bind_value find] at ok
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, rejectSubscriptTarget_var,
      rejectSetterOnly, valueSubscript, range, indices, var_indices prog r,
      pure_bind] at ok
  all_goals
    rw [bind_value marked, bind_value marked, bind_value (lookup_visible r s v found)] at ok
    simp only [noView, Bool.false_and, Bool.false_eq_true, ite_false] at ok
    split at ok
    · next iter => simp [noIter] at iter
    obtain ⟨_, s2, req, ok⟩ := bind_success ok
    rw [requireMutable_alias .call found access] at req
    cases m with
    | false => cases req
    | true =>
      cases req
      refine ⟨rfl, ?_⟩
      obtain ⟨mid, value, rest⟩ : ∃ mid, (assignValue prog r e).run s = .ok ((), mid) ∧ _ := by
        unfold assignValue
        split at ok
        · rename_i hc
          obtain ⟨t, s3, ty, ok⟩ := bind_success ok
          rw [placeTy_found found] at ty
          cases ty
          obtain ⟨_, mid, val, ok⟩ := bind_success ok
          refine ⟨mid, ?_, ok⟩
          simp only [hc, ite_true]
          rw [bind_value (placeTy_found found)]
          exact val
        · rename_i hc
          obtain ⟨t, s3, ty, ok⟩ := bind_success ok
          rw [placeTy_found found] at ty
          cases ty
          obtain ⟨_, conv, converted, ok⟩ := bind_success ok
          obtain ⟨_, mid, val, ok⟩ := bind_success ok
          refine ⟨mid, ?_, ok⟩
          simp only [hc, Bool.false_eq_true, ite_false]
          rw [bind_value (placeTy_found found), bind_value converted]
          exact val
      clear ok
      obtain ⟨w, s3, got, tail⟩ := bind_success rest
      clear rest
      have same : s3 = mid := readonly_lookup _ _ _ _ got
      subst same
      have finish {k : CheckM Unit} (run : (do
          checkConstructed prog (.var r) e
          requireUnchanged prog (.var r) s.changes.length
          k).run s3 = .ok ((), out)) :
          ∃ c, (checkConstructed prog (.var r) e).run s3 = .ok ((), c) ∧ k.run c = .ok ((), out) := by
        obtain ⟨_, c, cons, run⟩ := bind_success run
        obtain ⟨_, c', kept, last⟩ := bind_success run
        have same : c' = c := requireUnchanged_readonly prog _ _ _ _ _ kept
        exact ⟨c, cons, same ▸ last⟩
      split at tail
      · obtain ⟨vars, s4, got', tail⟩ := bind_success tail
        cases got'
        split at tail
        · obtain ⟨_, _, _, tail⟩ := bind_success tail
          cases tail
        · obtain ⟨c, cons, ends⟩ := finish tail
          exact ⟨_, c, value, cons, fun foundC whole => assignRef_end foundC access whole ends⟩
      · obtain ⟨c, cons, ends⟩ := finish tail
        exact ⟨_, c, value, cons, fun foundC whole => assignRef_end foundC access whole ends⟩

end MojoGrimoire.Check.RefFacts
