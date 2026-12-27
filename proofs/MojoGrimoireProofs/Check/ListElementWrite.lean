import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Check.StmtCases
import MojoGrimoireProofs.Check.RefFacts
import MojoGrimoireProofs.Check.ChangeRecords

/-! An assignment to a list element uses
the ordinary place path after validating its index and the receiver.
Integer subscript and struct getter rules cannot select this path. -/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup

/-- A list element is writable through the ordinary place path. Its
base provides neither a struct getter nor a setter-only subscript. -/
theorem listAssignmentPath {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    let p : Place := .index (.var x) i
    (rejectSetterOnly prog p).run s = .ok ((), s) ∧
      (valueSubscript prog p).run s = .ok (none, s) ∧
      (throughGetter prog p).run s = .ok (false, s) := by
  have typed : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  have tried : (tryCatch (placeTy prog (.var x)) fun _ => pure .unknown).run s = .ok (.list u, s) := by
    change Except.tryCatch ((placeTy prog (.var x)).run s) _ = _
    rw [typed]
    rfl
  dsimp only
  constructor
  · rw [rejectSetterOnly, rejectSetterOnly, pure_bind, StateT.run_bind, tried]
    change (rejectMisfit (missingGetter prog i s.resolved (some (.list u))) _).run s = _
    rw [missingGetter_list]
    rfl
  constructor
  · have tried : (tryCatch (placeTy prog (.var x)) fun err => do typePlace prog (.var x); throw err).run s =
        .ok (.list u, s) := by
      change Except.tryCatch ((placeTy prog (.var x)).run s) _ = _
      rw [typed]
      rfl
    unfold valueSubscript
    simp only [StateT.run_bind, tried]
    rfl
  · rw [throughGetter]
    rw [StateT.run_bind, tried]
    rfl

/-- Looking up an assignment receiver fails before any argument or index
check when its variable is out of scope. -/
theorem valueSubscript_varMissing {prog : Program} {s : State} {x : Name} (i : Expr)
    (missing : s.vars.find? (·.name == x) = none) :
    (valueSubscript prog (.index (.var x) i)).run s = .error (unknownName x) := by
  have typed : (placeTy prog (.var x)).run s = .error (unknownName x) := by
    rw [placeTy_var, StateT.run_bind, lookup_run, missing]
    rfl
  have tried : (tryCatch (placeTy prog (.var x)) fun err => do typePlace prog (.var x); throw err).run s =
      .error (unknownName x) := by
    rw [try_fails _ _ _ _ typed, typePlace_var, bind_assoc, StateT.run_bind, lookup_run, missing]
    rfl
  unfold valueSubscript
  simp only [StateT.run_bind, tried]
  rfl

/-- A list subscript has the shape step of a list element. -/
theorem shapeOf_listElement {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    (shapeOf prog (.index (.var x) i)).run s = .ok ((x, [.listElem]), s) := by
  have typed : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  have step : (tryCatch (do
      pure (match ← placeTy prog (.var x) with
        | .list _ | .string => ShapeStep.listElem
        | .num _ => .intElem
        | t => if ownsAlone t then .listElem else .arrayElem)) fun _ => pure .listElem : CheckM ShapeStep).run s = .ok (.listElem, s) := by
    change Except.tryCatch ((do pure (match ← placeTy prog (.var x) with
        | .list _ | .string => ShapeStep.listElem
        | .num _ => .intElem
        | t => if ownsAlone t then .listElem else .arrayElem) : CheckM ShapeStep).run s) _ = _
    rw [bind_value typed]
    rfl
  rw [shapeOf_index, shapeOf_var, pure_bind]
  dsimp only
  exact bind_value step

/-- A place on a local variable resolves to that place when there is no
reference binding at its root. -/
theorem resolvePlace_local {vars : List VarState} {p : Place} {v : VarState}
    (found : vars.find? (·.name == (splitPlace p).1) = some v)
    (notAlias : ∀ os ss m tmp, v.access ≠ .alias os ss m tmp) : resolvePlace vars p = [p] := by
  apply RefFacts.resolvePlace_plain
  intro candidate same
  rw [found] at same
  cases same
  cases access : v.access with
  | alias os ss m tmp => exact (notAlias os ss m tmp access).elim
  | _ => simp

/-- A list subscript is no element of a range. -/
theorem rangeIndexBase_list {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    (rangeIndexBase prog (.index (.var x) i)).run s = .ok (none, s) := by
  have typed : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  have base : (rangeIndexBase.indexed prog (.index (.var x) i)).run s = .ok ((u, none), s) := by
    unfold rangeIndexBase.indexed
    have root : (rangeIndexBase.indexed prog (.var x)).run s = .ok ((.list u, none), s) := by
      unfold rangeIndexBase.indexed
      rw [bind_value typed]
      rfl
    rw [bind_value root]
    rfl
  change Except.tryCatch ((do pure (← rangeIndexBase.indexed prog (.index (.var x) i)).2 : CheckM (Option Ty)).run s) _ = _
  rw [bind_value base]
  rfl

/-- The index of a list is checked as it is written. -/
theorem bareIntElemIndices_list {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    (bareIntElemIndices prog (.index (.var x) i)).run s = .ok (.index (.var x) i, s) := by
  have typed : (placeTy prog (.var x)).run s = .ok (.list u, s) := list ▸ placeTy_found found
  simp only [bareIntElemIndices, pure_bind]
  rw [bind_value typed]
  rfl

/-- A variable names no method. -/
theorem namesMethod_var (prog : Program) (x : Name) : namesMethod prog (.var x) = pure false := rfl

/-- A subscript of a variable in scope is no subscript of a prelude name,
so rejecting it as an assignment target passes. -/
theorem rejectSubscriptTarget_found {prog : Program} {s : State} {x : Name} {v : VarState} (i : Expr)
    (found : s.vars.find? (·.name == x) = some v) :
    (rejectSubscriptTarget prog (.index (.var x) i)).run s = .ok ((), s) := by
  have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
  have root : indexRoot (.index (.var x) i) = some x := by simp [indexRoot]
  unfold rejectSubscriptTarget
  simp only [root, namesMethod_var, pure_bind, Bool.false_eq_true, ite_false]
  split
  · rw [bind_value find, found]
    rfl
  · rw [bind_value (rejectLackedMember_found prog _ found), bind_value find, found]
    rfl

/-- When the root of a subscript is a list, the assignment uses
the ordinary place path and begins by checking the index. -/
theorem checkSimple_listElemPrefix {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty}
    (sig : FunDecl) (i e : Expr) (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) :
    let p : Place := .index (.var x) i
    let value := checkExprAs prog false e false (some p)
    (checkSimple prog sig (.assign p e)).run s = ((do
      checkIndices prog p
      let located ← mark
      unless ← throughGetter prog p do let _ ← placeTy prog p
      requireMutable p
      if listUnknown e || (wrongIntLiteral e).isSome then
        checkInitValue prog (← placeTy prog p) e value
      else
        convertLiteral prog (← placeTy prog p) e
        withStanding (standingLiteral e) <| typedFirst (valueOwn prog e) <| copyLast do
          let t ← tryCatch value fun err => do
            if err matches .implicitCopy _ && e matches .call .. | .method .. then
              expect (← placeTy prog p) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
            throw err
          let wanted ← placeTy prog p
          unless wanted == t || converts t wanted do throw (misfitOf e wanted t)
          convertPointer prog wanted e
      if let .iteratorArray os := (← lookup x).access then
        let vars := (← get).vars
        if (iteratorSources e).any fun q => iteratorOrigins vars q != os then
          let t ← placeTy prog p
          throw (.typeMismatch t t)
      checkConstructed prog p e
      requireUnchanged prog p located
      if (← placeTy prog (.var x)).isNum then
        requireUnchanged prog (.var x) s.changes.length
        let is ← intElemIndices prog p
        recheckLocs prog (← is.mapM fun i => do
          pure ((← lateLocs prog i).filter fun q => !dropCovered i q && !dropCovered e q, s.changes.length))
        is.forM fun i => if i matches .withDrops (.call ..) .. then checkGetterLoad prog none [] i else pure ()
      changePlace prog p
      let _ ← lookup x
      let next ← get
      let _ ← readPlace prog p
      set next) : CheckM Unit).run s := by
  dsimp only
  change (checkAssign prog (.index (.var x) i) e).run s = _
  rw [checkAssign_eq]
  obtain ⟨setter, noGetter, _⟩ := listAssignmentPath (prog := prog) i found list
  dsimp only
  rw [bind_value (rejectSubscriptTarget_found i found), bind_value setter, bind_value noGetter,
    bind_value (rangeIndexBase_list i found list)]
  have marked : mark.run s = .ok (s.changes.length, s) := rfl
  rw [bind_value marked, bind_value (bareIntElemIndices_list i found list)]
  simp only [splitPlace, splitPlace.indexed, Bool.true_or, ↓reduceIte]
  rfl

/-- An assignment to an element whose variable is missing fails before
the right-hand side is checked. -/
theorem checkSimple_listElemMissing {prog : Program} {s : State} {x : Name}
    (sig : FunDecl) (i e : Expr) (missing : s.vars.find? (·.name == x) = none) :
    ∃ err, (checkSimple prog sig (.assign (.index (.var x) i) e)).run s = .error err := by
  have ty : (placeTy prog (.var x)).run s = .error (unknownName x) := by
    rw [placeTy_var, StateT.run_bind, lookup_run, missing]
    rfl
  have caught : (tryCatch (placeTy prog (.var x)) fun _ => pure .unknown).run s = .ok (.unknown, s) := by
    change Except.tryCatch ((placeTy prog (.var x)).run s) _ = _
    rw [ty]
    rfl
  have setter : (rejectSetterOnly prog (.index (.var x) i)).run s = .ok ((), s) := by
    rw [rejectSetterOnly, rejectSetterOnly, pure_bind, StateT.run_bind, caught]
    rfl
  have find : (findVar x).run s = .ok (none, s) := by
    change Except.ok (s.vars.find? (·.name == x), s) = _
    rw [missing]
  have root : indexRoot (.index (.var x) i) = some x := by simp [indexRoot]
  change ∃ err, (checkAssign prog (.index (.var x) i) e).run s = _
  rw [checkAssign_eq]
  dsimp only
  have target : (∃ err, (rejectSubscriptTarget prog (.index (.var x) i)).run s = .error err) ∨
      (rejectSubscriptTarget prog (.index (.var x) i)).run s = .ok ((), s) := by
    unfold rejectSubscriptTarget
    simp only [root, namesMethod_var, pure_bind, Bool.false_eq_true, ite_false]
    split
    rotate_left
    rcases rejectLackedMember_cases prog s x typeSubscript with ⟨err, h⟩ | h
    · exact .inl ⟨err, by rw [StateT.run_bind, h]; rfl⟩
    rw [bind_value h]
    all_goals
      rw [bind_value find]
      simp only [Option.isNone_none, Bool.true_and]
      split
      · left
        cases unsubscriptablePreludeNames.lookup x with
        | some t => exact ⟨_, rfl⟩
        | none =>
          cases h : (checkIndexExprs prog (.index (.var x) i)).run s with
          | error err => exact ⟨err, by rw [StateT.run_bind, h]; rfl⟩
          | ok r => exact ⟨_, by rw [StateT.run_bind, h]; rfl⟩
      · exact .inr rfl
  rcases target with ⟨err, h⟩ | reject
  · exact ⟨err, by rw [StateT.run_bind, h]; rfl⟩
  · refine ⟨unknownName x, ?_⟩
    rw [bind_value reject, bind_value setter, StateT.run_bind, valueSubscript_varMissing i missing]
    rfl

end MojoGrimoire.Check
