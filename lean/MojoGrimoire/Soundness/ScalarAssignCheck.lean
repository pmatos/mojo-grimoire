import MojoGrimoire.Soundness.ScalarWriteEffect

/-! A successful assignment to a scalar local checks its value, records a
whole-place change, and replaces the same binding with a filled one. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarStmtCheck

namespace ScalarAssign

theorem forIn_yield {α β : Type} (xs : List α) (f : α → β → CheckM (ForInStep β))
    (skip : ∀ x ∈ xs, ∀ b, f x b = pure (.yield b)) (b : β) :
    forIn xs b f = pure b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, skip x (by simp), pure_bind]
    exact ih (fun y hy => skip y (by simp [hy])) b

theorem invalidatedBy_owned {prog : Program} {s : Check.State} (m : Shape)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access) :
    (invalidatedBy prog m).run s = .ok ([], s) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  unfold invalidatedBy
  rw [bindOk _ get]
  rw [forIn_yield s.vars _ (by
    intro v member acc
    rcases locals v member with h | h <;> rw [h] <;> rfl)]
  rfl

theorem recordOwned {prog : Program} {s : Check.State} {v : VarState} {x : Name}
    (found : s.vars.find? (·.name == x) = some v) (locals : ∀ u ∈ s.vars, ScalarAccess u.access) :
    (changePlace prog (.var x)).run s = .ok ((), {s with changes := s.changes ++ [(x,[])]}) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  have owned := locals v (List.mem_of_find?_eq_some found)
  have places : resolvePlace s.vars (.var x) = [.var x] := by
    unfold resolvePlace
    change (match s.vars.find? (·.name == x) with
      | some ⟨_, _, .alias os _ _ _, _, _, _, _, _⟩ => os.map (rebase · (.var x))
      | _ => [Place.var x]) = _
    rw [found]
    rcases owned with h | h <;> (cases v; simp_all)
  unfold changePlace recordChange
  rw [bindOk _ get, places]
  simp only [List.forIn_cons, List.forIn_nil, shapeOf, pure_bind, bind_assoc]
  rw [bindOk _ (invalidatedBy_owned (prog := prog) (x,[]) locals)]
  change Except.ok (ε := CheckError) ((), {s with stale := union s.stale [], changes := s.changes ++ [(x,[])]}) = _
  simp [union]

theorem wholeFilter (us : List Path) : us.filter (fun p => !([].isPrefixOf p)) = [] := by
  simp [List.filter_eq_nil_iff]

theorem wholeInit (prog : Program) (us : List Path) (t : Ty) : initPart prog us t [] = [] := by
  unfold initPart
  rw [wholeFilter]
  rfl

theorem wholeHeld (us : List Path) : initialized (uninitialize us []) [] = false := by
  unfold uninitialize
  split
  · rename_i h
    obtain ⟨p, mem, _⟩ := List.any_eq_true.mp h
    have nonempty : us ≠ [] := fun nil => by simp [nil] at mem
    cases us <;> simp_all [initialized]
  · simp [initialized]

theorem assignmentValue {prog : Program} {s : Check.State} {e : Expr} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (mode : ScalarMode s)
    (fragment : ScalarFunctions prog) (locals : ScalarVars s.vars) (scalar : scalarExpr e = true) :
    CheckReads (typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch (checkExpr prog e) fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog (.var x)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      expect (← placeTy prog (.var x)) t) s (fun _ => ScalarTypedAs prog (Strict s) s.vars e v.ty) := by
  apply CheckReads.typedFirst
  apply CheckReads.copyLast
  apply CheckReads.bind (P := ScalarTypedAs prog (Strict s) s.vars e)
  · apply CheckReads.catchAll (checkedScalarExpr mode fragment locals.noTemps locals.access scalar false)
    intro err
    cases e <;> first
      | (solve | cases scalar)
      | (simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact CheckReads.fail _)
      | (repeat' first | exact CheckReads.fail _ | (apply CheckReads.afterAny; intro _ _) | split)
  · intro t typed val last ok
    rw [bindOk _ (typeOf_var found)] at ok
    exact (expectSame .call v.ty _).weaken (fun _ same => same ▸ typed) val last ok

theorem builtInPrefix {prog : Program} {s s' : Check.State} (x : Name) (body : CheckM Unit)
    (ok : (if builtinName prog x then do
      if (← findVar x).isNone then throw (CheckError.immutablePlace (.var x))
      body
    else body).run s = .ok ((),s')) : body.run s = .ok ((),s') := by
  split at ok
  · have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
    rw [bindOk _ find] at ok
    split at ok
    · contradiction
    · exact ok
  · exact ok

theorem scalarConstructed {prog : Program} {p : Place} {e : Expr} (fragment : ScalarFunctions prog)
    (scalar : scalarExpr e = true) : checkConstructed prog p e = pure () := by
  cases e using scalarExpr_induct with
  | case1 | case2 | case3 | case5 | case6 => rfl
  | case4 f =>
    simp only [checkConstructed]
    cases hc : callSig prog f with
    | error => funext s; rfl
    | ok sig =>
      obtain ⟨fd, callee, rfl⟩ := fragment.signature hc
      have byVal : byValueIn prog fd.result = true := by
        rcases fragment.result callee.mem with h | h | h <;> simp [byValueIn, Ty.byValue, h]
      simp only [funSig, callee.origin, byVal, Option.isNone_none, Bool.false_or, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, ite_false]
      funext s; rfl
  | case7 _ other => simp [other] at scalar

theorem partEndReads (prog : Program) (s : Check.State) (v : VarState) :
    CheckReads (checkPartEnd prog v []) s (fun _ => True) := by
  have reject (err : CheckError) : CheckReads (flowThrowAt .ends err) s (fun _ => True) := by
    unfold flowThrowAt flowCheckAt
    apply CheckReads.bind (CheckReads.get s)
    intro state _
    split <;>
      first | exact CheckReads.fail _ | exact CheckReads.pure _ trivial
  have gate (test : Bool) :
      CheckReads (if test then flowThrowAt .ends (CheckError.partiallyDestroyed v.name) else pure ()) s
        (fun _ => True) := by
    cases test <;> first | exact reject _ | exact CheckReads.pure _ trivial
  exact gate _

theorem assignedSource {prog : Program} {sig : FunDecl} {s s' : Check.State} {x : Name} {e : Expr}
    (mode : ScalarMode s) (fragment : ScalarFunctions prog) (locals : ScalarVars s.vars)
    (scalar : scalarExpr e = true)
    (ok : (checkSimple prog sig (.assign (.var x) e)).run s = .ok ((),s')) :
    ∃ old new : VarState, s.vars.find? (·.name == x) = some old ∧ old.access = .owned ∧
      old.name = x ∧ new.name = x ∧ scalarLayout old = scalarLayout new ∧ ScalarTypedAs prog (Strict s) s.vars e old.ty ∧
      initialized new.uninit [] = true ∧ initialized new.held [] = false ∧
      s' = {s with vars := setVar.go new s.vars, changes := s.changes ++ [(x,[])]} := by
  unfold checkSimple at ok
  simp only [scalarExprModes fragment.1 scalar false false (some (.var x)) false, rejectSetterOnly, valueSubscript, plainIndices, indicesOf_var, throughGetter,
    pure_bind, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  have marked : mark.run s = .ok (s.changes.length,s) := rfl
  have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
  generalize rhsEq : (typedFirst (valueOwn prog e) <| copyLast do
    let t ← tryCatch (checkExprAs prog false e) fun err => do
      if err matches .implicitCopy _ && e matches .call .. | .method .. then
        expect (← placeTy prog (.var x)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
      throw err
    expect (← placeTy prog (.var x)) t) = rhs at ok
  have noList : checkInitValue.match_7 (fun _ => Bool) e (fun _ => true) (fun _ => false) = false := by
    cases e <;> first | rfl | cases scalar
  have wrong : wrongIntLiteral e = none := by cases e <;> first | rfl | cases scalar
  have leftPlace (k : CheckM Unit) : checkSimple.match_5 (fun _ => CheckM Unit) e
      (fun _ _ _ => k) (fun _ => k) = k := by
    cases e <;> try rfl
    rename_i op lhs right
    cases lhs <;> rfl
  simp only [noList, wrong, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    scalarConstructed fragment scalar, pure_bind, leftPlace] at ok
  have run := builtInPrefix x _ (prog := prog) ok
  rw [bindOk _ marked, bindOk _ get] at run
  clear ok
  cases found : s.vars.find? (·.name == x) with
  | none =>
    have missing : (lookup x).run s = .error (.unknownVariable x) := by
      unfold lookup; rw [bindOk _ find, found]; rfl
    have noTy : (placeTy prog (.var x)).run s = .error (.unknownVariable x) := by
      rw [placeTy, bindError _ missing]
    rw [bindError _ noTy] at run
    contradiction
  | some old =>
    have name : old.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    have owned : old.access = .owned := by
      rcases (locals.access old (List.mem_of_find?_eq_some found)).1 with owned | readOnly
      · exact owned
      · have immutable : (requireMutable (.var x)).run s =
            .error (Fit.call.misfit (CheckError.immutablePlace (.var x))) := by
          unfold requireMutable
          simp only [splitPlace]
          rw [bindOk _ (lookup_found found), readOnly]
          rfl
        rw [bindOk _ (typeOf_var found), bindError _ immutable] at run
        contradiction
    have mutableRun : (requireMutable (.var x)).run s = .ok ((),s) := by
      unfold requireMutable
      simp only [splitPlace]
      rw [bindOk _ (lookup_found found), owned]
      rfl
    rw [bindOk _ (typeOf_var found), bindOk _ mutableRun] at run
    obtain ⟨⟨⟩,mid,rightOk,rest⟩ := bind_ok run
    rw [← rhsEq] at rightOk
    obtain ⟨midEq, typed⟩ := assignmentValue (prog := prog) found mode fragment locals scalar () mid rightOk
    subst mid
    let changed := {s with changes := s.changes ++ [(x,[])]}
    have record : (changePlace prog (.var x)).run s = .ok ((),changed) :=
      recordOwned found (fun v mem => (locals.access v mem).1)
    have foundAgain : changed.vars.find? (·.name == x) = some old := found
    simp only [splitPlace] at rest
    rw [bindOk _ record, bindOk _ (lookup_found foundAgain)] at rest
    simp only [owned, splitPlace.indexed, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨⟨⟩,last,ended,finish⟩ := bind_ok rest
    obtain ⟨lastEq, _⟩ := partEndReads prog changed old () last ended
    subst last
    have stateOf {new : VarState} (update : (setVar new).run changed = .ok ((),s')) :
        s' = {s with vars := setVar.go new s.vars, changes := s.changes ++ [(x,[])]} := by
      change Except.ok (ε := CheckError) ((), {changed with vars := setVar.go new s.vars}) = _ at update
      exact (congrArg Prod.snd (Except.ok.inj update)).symm
    refine ⟨old, _, rfl, owned, name, ?_, ?_, typed, ?_, ?_, stateOf finish⟩
    · exact name
    · simp [scalarLayout, owned]
    · rw [wholeInit]; rfl
    · exact wholeHeld _

end ScalarAssign

/-- An accepted assignment to an owned scalar runs safely where the checker
validates ownership, writes exactly that variable, and preserves
reachability, the phase and which checks are on. -/
theorem checkedScalarAssign {prog : Program} {sig : FunDecl} {res : Ty} {s s' : Check.State}
    {x : Name} {e : Expr} (mode : ScalarMode s) (fragment : ScalarFunctions prog)
    (locals : ScalarVars s.vars) (scalar : scalarExpr e = true)
    (ok : (checkSimple prog sig (.assign (.var x) e)).run s = .ok ((),s')) :
    (Strict s → RunsStmt prog res s.vars s'.vars true (.assign (.var x) e)) ∧
      ScalarChanges (· == x) s.vars s'.vars ∧
      s'.live = s.live ∧ s'.phase = s.phase ∧ s'.allChecks = s.allChecks := by
  obtain ⟨old, new, found, owned, oldName, newName, layout, typed, full, held, state⟩ :=
    ScalarAssign.assignedSource mode fragment locals scalar ok
  have access : old.access = new.access := congrArg (fun q => q.2.2) layout
  have type : old.ty = new.ty := congrArg (fun q => q.2.1) layout
  have member := List.mem_of_find?_eq_some found
  subst s'
  refine ⟨fun strict => ?_, ?_, rfl, rfl, rfl⟩
  · rw [← oldName]
    exact RunsStmt.assign member owned (newName.trans oldName.symm) type.symm
      access.symm (typed.strict strict)
      (fun _ hw => filledScalarCell (access ▸ owned) (type ▸ hw) held)
  · rw [← newName]
    exact ScalarChanges.assign locals.distinct (newName ▸ found) layout full held

end MojoGrimoire.Soundness
