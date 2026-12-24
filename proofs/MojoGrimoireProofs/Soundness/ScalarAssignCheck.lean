import MojoGrimoireProofs.Soundness.ScalarWriteEffect
import MojoGrimoireProofs.Check.StmtCases
import MojoGrimoireProofs.Check.ConstructedReads

/-! A successful assignment to a scalar local checks its value, records a
whole-place change, and replaces the same binding with a filled one. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck ScalarStmtCheck

namespace ScalarAssign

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

/-- An assignment whose right-hand side is no contextual list literal
checks that the value has the assigned place's type. A copy retry is
used for diagnostics and cannot establish successful acceptance. -/
theorem assignmentValueReads {prog : Program} {s : Check.State} {p : Place} {e : Expr} {u : Ty}
    {Q : Ty → Prop} (fixed : ∀ t, Q t → fixedTy t = true)
    (target : CheckReads (placeTy prog p) s (· = u))
    (value : CheckReads (checkExpr prog e) s Q) :
    CheckReads (typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch (checkExpr prog e) fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog p) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      let wanted ← placeTy prog p
      unless wanted == t || converts t wanted do throw (misfitPointer wanted t)) s (fun _ => Q u) := by
  apply CheckReads.typedFirst
  apply CheckReads.copyLast
  apply CheckReads.bind (P := Q)
  · apply CheckReads.catchAll value
    intro err
    cases e <;> first
      | (simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact CheckReads.fail _)
      | (repeat' first | exact CheckReads.fail _ | (apply CheckReads.afterAny; intro _ _) | split)
  · intro t typed
    apply CheckReads.bind target
    intro actual actualType
    subst actual
    exact (fitsAssigned u t (fixed t typed)).weaken (fun _ same => same ▸ typed)

/-- A variable of the function's frame is no view and walks over no list. -/
theorem plainTarget {L R : List Name} {P : List (Name × Ty)} {vars : List VarState} {v : VarState}
    (locals : LocalVars L R P vars) (mem : v ∈ vars) :
    isView v.ty = false ∧ isIterator v.ty = false := by
  rcases locals v mem with ⟨-, -, ⟨-, ⟨-, h | h⟩ | ⟨-, _, h, rfl | rfl⟩⟩ | ⟨-, -, _, h, -⟩⟩ | ⟨-, -, -, h | h, -⟩ <;>
    rw [h] <;> exact ⟨rfl, rfl⟩

/-- An assignment whose target is a variable in scope runs its remaining
steps: a variable passes the declaration target and is no subscript. -/
theorem declarationPrefix {prog : Program} {s s' : Check.State} (x : Name) (e : Expr)
    (body : CheckM Unit)
    (ok : (if declarationTarget prog x then do
      if (← findVar x).isNone then rejectDeclaration prog x e
      body
    else body).run s = .ok ((),s')) : body.run s = .ok ((),s') := by
  split at ok
  · have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
    rw [bindOk _ find] at ok
    split at ok
    · rw [StateT.run_bind] at ok
      cases h : (rejectDeclaration prog x e).run s with
      | error err => rw [h] at ok; contradiction
      | ok r => exact absurd h (rejectDeclaration_fails prog x e s r)
    · exact ok
  · exact ok

/-- The check of a result built in the assigned place reads the state. -/
theorem constructedReads (prog : Program) (p : Place) (e : Expr) (s : Check.State) :
    CheckReads (checkConstructed prog p e) s (fun _ => True) :=
  CheckReads.ofReadOnly (checkConstructed_reads prog p e) s

/-- A rejection of an end of a value gives nothing and keeps the state. -/
theorem endGateReads (test : Bool) (err : CheckError) (s : Check.State) :
    CheckReads (if test then flowThrowAt .ends err else pure ()) s (fun _ => True) := by
  cases test
  · exact CheckReads.pure _ trivial
  · refine CheckReads.ofReadOnly ?_ s
    exact Check.TypeCleanup.throw_readonly _ _

theorem partEndReads (prog : Program) (s : Check.State) (v : VarState) :
    CheckReads (checkPartEnd prog v []) s (fun _ => True) := endGateReads _ _ s

/-- The check that an old value may be destroyed reads the state. -/
theorem abandonedReads (prog : Program) (s : Check.State) (v : VarState) :
    CheckReads (checkAbandoned prog v) s (fun _ => True) := by
  unfold checkAbandoned requireDeinitable
  split
  · exact endGateReads _ _ s
  · split
    · refine CheckReads.ofReadOnly ?_ s
      unfold flowThrowAt flowCheckAt
      refine Check.CallInput.Preserves.get.bind fun _ => ?_
      split <;> first | exact Check.CallInput.Preserves.pure _ | exact Check.CallInput.Preserves.throw _
    · exact CheckReads.pure _ trivial

/-- An accepted whole-root assignment records a filled version of its
previous local. The checked result type comes from its right-hand side. -/
theorem assignedRootSource {L R : List Name} {P : List (Name × Ty)}
    {prog : Program} {sig : FunDecl} {s s' : Check.State} {e : Expr} {x : Name} {Q : Ty → Prop}
    (locals : ScalarVars L R P s.vars) (notR : x ∉ R)
    (valueMode : checkExprAs prog false e false (some (.var x)) = checkExpr prog e)
    (noList : listUnknown e = false)
    (wrong : wrongIntLiteral e = none) (fixed : ∀ t, Q t → fixedTy t = true)
    (checked : CheckReads (checkExpr prog e) (booked s ⟨s.slotted, s.slotFrom, standingLiteral e⟩) Q)
    (ok : (checkSimple prog sig (.assign (.var x) e)).run s = .ok ((),s')) :
    ∃ old new : VarState, s.vars.find? (·.name == x) = some old ∧
      (old.access = .owned ∨ old.access = .mutable) ∧ old.name = x ∧ new.name = x ∧
      scalarLayout old = scalarLayout new ∧ Q old.ty ∧ initialized new.uninit [] = true ∧
      initialized new.held [] = false ∧ s' = {s with vars := setVar.go new s.vars, changes := s'.changes} := by
  unfold checkSimple at ok
  rw [Check.checkAssign_eq] at ok
  have range : rangeIndexBase prog (.var x) = pure none := rfl
  have indices : bareIntElemIndices prog (.var x) = pure (.var x) := rfl
  simp only [valueMode, Check.rejectSubscriptTarget_var prog x, rejectSetterOnly, valueSubscript, range,
    indices, indicesOf_var, pure_bind, noList, wrong, Option.isSome_none, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte] at ok
  have marked : mark.run s = .ok (s.changes.length,s) := rfl
  have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
  have run := declarationPrefix x e _ ok
  rw [bindOk _ marked] at run
  clear ok
  cases found : s.vars.find? (·.name == x) with
  | none =>
    obtain ⟨v, _, got, _⟩ := bind_ok run
    unfold lookup at got
    rw [bindOk _ find, found] at got
    contradiction
  | some old =>
    have name : old.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨noView, noIter⟩ := plainTarget locals.access mem
    rw [bindOk _ (lookup_found found)] at run
    simp only [noView, Bool.false_eq_true, ↓reduceIte] at run
    split at run
    · next iter => simp [noIter] at iter
    have writable : old.access = .owned ∨ old.access = .mutable := by
      rcases locals.access.access mem (name ▸ notR) with owned | readOnly | mutable
      · exact .inl owned
      · have immutable : (requireMutable (.var x)).run s =
            .error (Fit.call.misfit (CheckError.immutablePlace (.var x))) := by
          unfold requireMutable
          simp only [splitPlace]
          rw [bindOk _ (lookup_found found), readOnly]
          rfl
        rw [bindError _ immutable] at run
        contradiction
      · exact .inr mutable
    have plainOld : ScalarAccess old.access := by rcases writable with h | h <;> simp [h, ScalarAccess]
    have mutableRun : (requireMutable (.var x)).run s = .ok ((),s) := by
      unfold requireMutable
      simp only [splitPlace]
      rw [bindOk _ (lookup_found found)]
      rcases writable with h | h <;> rw [h] <;> rfl
    rw [bindOk _ mutableRun, bindOk _ (typeOf_var found)] at run
    obtain ⟨⟨⟩, conv, converted, run⟩ := bind_ok run
    obtain ⟨convEq, -⟩ := convertLiteral_reads prog old.ty e s s.changes _ _ converted
    generalize conv.changes = b at convEq
    subst conv
    obtain ⟨⟨⟩,mid,rightOk,rest⟩ := bind_ok run
    have target : CheckReads (placeTy prog (.var x)) (booked s ⟨s.slotted, s.slotFrom, standingLiteral e⟩)
        (· = old.ty) := by
      intro c t s' ok
      rw [typeOf_var (s := {s with changes := c, standing := standingLiteral e}) found] at ok
      cases ok
      exact ⟨rfl, rfl⟩
    obtain ⟨midEq, typed⟩ := standingReads (assignmentValueReads fixed target checked) b () mid rightOk
    generalize mid.changes = c at midEq
    subst mid
    have noPointer : holdsPointer old.ty = false := locals.access.varOrigins.plain old mem
    simp only [splitPlace, bind_pure_unit] at rest
    rw [bindOk _ (lookup_found (s := {s with changes := c}) found)] at rest
    split at rest
    · next arr => rcases writable with h | h <;> rw [h] at arr <;> cases arr
    obtain ⟨⟨⟩, afterBuild, built, rest⟩ := bind_ok rest
    obtain ⟨buildEq, _⟩ := constructedReads prog (.var x) e s c () afterBuild built
    generalize afterBuild.changes = d at buildEq
    subst afterBuild
    obtain ⟨⟨⟩, afterKept, unchanged, rest⟩ := bind_ok rest
    obtain ⟨keptEq, _⟩ := requireUnchangedReads prog (.var x) s.changes.length s d () afterKept unchanged
    generalize afterKept.changes = d' at keptEq
    subst afterKept
    let changed := {s with changes := d'.push (x,[])}
    have record : (changePlace prog (.var x)).run {s with changes := d'} = .ok ((),changed) :=
      recordScalar (s := {s with changes := d'}) locals.access.varOrigins
        fun w seen => by rw [show w = old by rw [found] at seen; cases seen; rfl]; exact plainOld.notAlias
    have foundAgain : changed.vars.find? (·.name == x) = some old := found
    rw [bindOk _ record, bindOk _ (lookup_found foundAgain)] at rest
    have writable' := writable
    rcases writable' with h | h <;>
      simp only [h, splitPlace.indexed, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil] at rest
    all_goals
      obtain ⟨⟨⟩,left,abandoned,rest⟩ := bind_ok rest
      obtain ⟨leftEq, _⟩ := abandonedReads prog changed old changed.changes () left abandoned
      generalize left.changes = d at leftEq
      subst left
      obtain ⟨⟨⟩,last,ended,finish⟩ := bind_ok rest
      obtain ⟨lastEq, _⟩ := partEndReads prog changed old d () last ended
      generalize last.changes = d at lastEq
      subst last
      have stateOf {new : VarState} (update : (setVar new).run {changed with changes := d} = .ok ((),s')) :
          s' = {s with vars := setVar.go new s.vars, changes := s'.changes} := by
        change Except.ok (ε := CheckError) ((), {s with vars := setVar.go new s.vars, changes := d}) = _ at update
        cases update
        rfl
      simp only [noPointer, Bool.false_eq_true, ite_false, bind_pure_unit] at finish
      refine ⟨old, _, rfl, writable, name, ?_, ?_, typed, ?_, ?_, stateOf finish⟩
      · exact name
      · simp [scalarLayout, h]
      · rw [wholeInit]; rfl
      · exact wholeHeld _

/-- The shared whole-place assignment argument specializes to scalar
operands, which have neither contextual list typing nor a conflicting
construction. -/
theorem assignedSource {L R : List Name} {P : List (Name × Ty)}
    {prog : Program} {sig : FunDecl} {s s' : Check.State} {x : Name} {e : Expr}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars) (notR : x ∉ R)
    (h : opExpr prog P e = true) (uses : opListUses prog L R e = true)
    (ok : (checkSimple prog sig (.assign (.var x) e)).run s = .ok ((), s')) :
    ∃ old new : VarState, s.vars.find? (·.name == x) = some old ∧
      (old.access = .owned ∨ old.access = .mutable) ∧ old.name = x ∧ new.name = x ∧
      scalarLayout old = scalarLayout new ∧ ScalarTypedAs prog (Strict s) s.vars e old.ty ∧
      initialized new.uninit [] = true ∧ initialized new.held [] = false ∧
      s' = {s with vars := setVar.go new s.vars, changes := s'.changes} := by
  have noList : listUnknown e = false := by
    cases e <;> first | rfl | simp [opExpr] at h
  have wrong : wrongIntLiteral e = none := by cases e <;> first | rfl | simp [opExpr] at h
  exact assignedRootSource locals notR (scalarExprModes (opArg_of_expr h) false false (some (.var x)) false)
    noList wrong (fun _ => typed_fixed) (checkedScalarExpr (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment locals.noTemps locals.access h uses false) ok

end ScalarAssign

/-- An accepted assignment to an owned scalar or a `mut` parameter runs safely where the checker
validates ownership, writes exactly that variable, and preserves
reachability, the phase and which checks are on. -/
theorem checkedScalarAssign {L R : List Name} {P : List (Name × Ty)} {prog : Program} {sig : FunDecl} {res : Ty} {s s' : Check.State}
    {x : Name} {e : Expr} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (locals : ScalarVars L R P s.vars) (notR : x ∉ R) (h : opExpr prog P e = true)
    (avoid : opListUses prog L R e = true) (ok : (checkSimple prog sig (.assign (.var x) e)).run s = .ok ((),s')) :
    (Strict s → RunsStmt prog res s.vars s'.vars true (.assign (.var x) e)) ∧
      ScalarChanges (· == x) s.vars s'.vars ∧
      s'.live = s.live ∧ s'.phase = s.phase ∧ errorEdges s' = errorEdges s := by
  obtain ⟨old, new, found, writable, oldName, newName, layout, typed, full, held, state⟩ :=
    ScalarAssign.assignedSource mode fragment locals notR h avoid ok
  have access : old.access = new.access := congrArg (fun q => q.2.2) layout
  have type : old.ty = new.ty := congrArg (fun q => q.2.1) layout
  have member := List.mem_of_find?_eq_some found
  rw [state]
  refine ⟨fun strict => ?_, ?_, rfl, rfl, rfl⟩
  · rw [← oldName]
    have scalarAccess : ScalarAccess new.access := by
      rw [← access]
      rcases writable with h | h
      · exact .inl h
      · exact .inr (.inr h)
    exact RunsStmt.assign member (newName.trans oldName.symm) type.symm
      access.symm writable (typed.strict strict) (typed.valueTy (opExpr_notConstruct h))
      (fun _ hw => filledScalarCell scalarAccess (type ▸ hw) held)
  · rw [← newName]
    exact ScalarChanges.assign locals.distinct (newName ▸ found) layout full held

end MojoGrimoire.Soundness
