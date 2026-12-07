import MojoGrimoire.Check.ElaborationTypeRead

/-!
What checking an element `xs[i]` of a list variable `xs` does, one
function of the checker at a time. The place has the type of the list's
elements, and reading it needs the whole list initialized: the checker
follows no single element. In the type and flow phases, checking the
place's indices is checking `i` as an index of a list, and nothing more. A
proof elsewhere reaches these functions through the lemmas here
(ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup

/-- Looking up the variable `x` gives the innermost variable of that name
and changes nothing. -/
theorem lookup_run {s : State} {x : Name} {v : VarState} (found : s.vars.find? (·.name == x) = some v) :
    (lookup x).run s = .ok (v, s) := by
  have get : (findVar x).run s = .ok (some v, s) := by
    change Except.ok (ε := CheckError) (s.vars.find? (·.name == x), s) = _
    rw [found]
  unfold lookup
  rw [StateT.run_bind, get]
  rfl

/-- A variable has its declared type. -/
theorem placeTy_found {prog : Program} {s : State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) : (placeTy prog (.var x)).run s = .ok (v.ty, s) := by
  rw [placeTy, StateT.run_bind, lookup_run found]
  rfl

/-- An element of a list variable has the type of the list's elements. -/
theorem placeTy_elem {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty}
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) (i : Expr) :
    (placeTy prog (.index (.var x) i)).run s = .ok (u, s) := by
  rw [placeTy, StateT.run_bind, placeTy_found found, list]
  rfl

/-- The type of a variable found from its form is its declared type. -/
theorem operandTy_var {prog : Program} {s : State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) :
    (operandTy prog (.place (.var x))).run s = .ok (some v.ty, s) := by
  have form : (operandTy.formTy prog (.place (.var x))).run s = .ok (some v.ty, s) := by
    rw [operandTy.formTy, StateT.run_bind, placeTy_found found]
    rfl
  change Except.tryCatch ((operandTy.formTy prog (.place (.var x))).run s) _ = _
  rw [form]
  rfl

/-- Checking a place as an expression checks its indices, then uses it. -/
theorem checkExprAs_place (prog : Program) (asRef : Bool) (p : Place) (late : Bool) (target : Option Place)
    (arg : Bool) :
    checkExprAs prog asRef (.place p) late target arg = (do checkIndices prog p; usePlace prog asRef p) := by
  rw [checkExprAs]

/-- Reading an element of a list variable that is no reference bound with
`ref` gives the type of the list's elements and changes nothing. On a
reachable path of the flow phase, the list is initialized. -/
theorem readPlace_elem {prog : Program} {s s' : State} {x : Name} {v : VarState} {u t : Ty} {i : Expr}
    (found : s.vars.find? (·.name == x) = some v) (notAlias : ∀ os m o e, v.access ≠ .alias os m o e)
    (list : v.ty = .list u) (ok : (readPlace prog (.index (.var x) i)).run s = .ok (t, s')) :
    t = u ∧ s' = s ∧ (s.live = true ∧ s.phase = .flow → initialized v.uninit [] = true) := by
  have same : s' = s := read_readonly prog _ s s' t ok
  unfold readPlace at ok
  obtain ⟨_, mid, typed, ok⟩ := bind_success ok
  rw [placeTy_elem found list] at typed
  cases typed
  simp only [splitPlace] at ok
  obtain ⟨w, mid, look, ok⟩ := bind_success ok
  rw [lookup_run found] at look
  cases look
  split at ok
  · rename_i os m o e h
    exact absurd h (notAlias os m o e)
  obtain ⟨_, mid, init, ok⟩ := bind_success ok
  cases ok
  refine ⟨rfl, same, fun ⟨live, flow⟩ => ?_⟩
  by_cases valid : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = true
  · exact (Bool.and_eq_true_iff.mp valid).1
  · simp only [requireInit, splitPlace, valid, Bool.false_eq_true, ite_false] at init
    unfold flowThrow flowThrowAt flowCheckAt at init
    obtain ⟨st, mid', got, init⟩ := bind_success init
    cases got
    simp [live, flow] at init
    cases init

/-- Whether a later change invalidates a place only reads the state. -/
theorem requireUnchanged_readonly (prog : Program) (p : Place) (k : Nat) : ReadOnly (requireUnchanged prog p k) := by
  unfold requireUnchanged
  apply Preserves.get.bind
  intro s
  dsimp only
  split
  · exact Preserves.pure _
  · refine Preserves.bind (Preserves.loop _ _ _ fun q _ _ => ?_) fun _ => Preserves.pure _
    refine (shape_readonly prog q).bind fun _ => ?_
    split
    · exact (throw_readonly _ _).bind fun _ => Preserves.pure _
    · exact Preserves.pure _

/-- In the type and flow phases, checking the indices of an element `x[i]`
of a list variable is checking `i` as an index of the list: when that
leaves the variables and the phase as they were, the subscript of the
list and the test of a constant index change nothing more. -/
theorem checkIndices_elem {prog : Program} {s s' : State} {x : Name} {v : VarState} {u : Ty} {i : Expr}
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) (phase : s.phase ≠ .inst)
    (quiet : s.allChecks = false)
    (keeps : ∀ mid, (checkIndex prog (some (.list u)) i).run s = .ok ((), mid) →
      mid.vars = s.vars ∧ mid.phase = s.phase ∧ mid.allChecks = s.allChecks)
    (ok : (checkIndices prog (.index (.var x) i)).run s = .ok ((), s')) :
    (checkIndex prog (some (.list u)) i).run s = .ok ((), s') := by
  rw [checkIndices] at ok
  have ok := typed_first_ok _ _ _ _ _ ok
  rw [indicesOf, indicesOf] at ok
  obtain ⟨_, _, done, ok⟩ := bind_success ok
  cases done
  obtain ⟨k, _, marked, ok⟩ := bind_success ok
  cases marked
  obtain ⟨b, _, base, ok⟩ := bind_success ok
  rw [operandTy_var found, list] at base
  cases base
  obtain ⟨_, mid, index, ok⟩ := bind_success ok
  obtain ⟨vars, phase', quiet'⟩ := keeps mid index
  have found' : mid.vars.find? (·.name == x) = some v := vars ▸ found
  have typed : (placeTy prog (.var x)).run mid = .ok (.list u, mid) := list ▸ placeTy_found found'
  obtain ⟨_, sub, subscripted, tail⟩ := bind_success ok
  have same : sub = mid := by
    unfold subscript at subscripted
    obtain ⟨_, m1, un, rest⟩ := bind_success subscripted
    obtain rfl : m1 = mid := requireUnchanged_readonly prog _ _ _ _ _ un
    obtain ⟨b, m2, may, rest⟩ := bind_success rest
    obtain rfl : m2 = m1 := subscripts_readonly _ _ _ _ may
    cases b with
    | false => cases rest; rfl
    | true =>
      simp only [ite_true] at rest
      obtain ⟨t, m3, ty, rest⟩ := bind_success rest
      rw [typed] at ty
      cases ty
      cases rest
      rfl
  subst same
  suffices s' = sub by rw [this]; exact index
  cases const : constInt i with
  | none =>
    simp only [const] at tail
    cases tail
    rfl
  | some k =>
    simp only [const] at tail
    obtain ⟨t, m1, ty, tail⟩ := bind_success tail
    rw [typed] at ty
    cases ty
    have atState : (get : CheckM State).run sub = .ok (sub, sub) := rfl
    have silent (err : CheckError) : (instRecord (.fail err)).run sub = .ok ((), sub) := by
      unfold instRecord
      rw [StateT.run_bind, atState]
      have notInst : (sub.phase == .inst) = false := by
        rw [phase']
        cases h : s.phase <;> first | rfl | exact absurd h phase
      simp only [bind, Except.bind, quiet', quiet, notInst, Bool.false_eq_true, ite_false]
      rfl
    simp only [fixedLength, Option.isSome_none, Bool.false_eq_true, ite_false] at tail
    split at tail
    · obtain ⟨_, m2, rec, tail⟩ := bind_success tail
      rw [silent] at rec
      cases rec
      cases tail
      rfl
    · cases tail
      rfl

/-- An argument that is a place, passed to a `read` parameter, is checked
by reference as an expression, and then against the parameter's type. -/
theorem checkArg_readPlace (prog : Program) (fit : Fit) (callee x : Name) (t : Ty) (load : ArgLoad) (p : Place) :
    checkArg prog fit callee ⟨.read, x, t⟩ load (.place p) = (do
      expectArg fit t (← checkExprAs prog true (.place p))
      pure ([p], ← mark)) := by
  have skip : rejectIntElemArg prog .read p (checkIndices prog p) = pure () := rfl
  have pass : passPlace prog fit callee .read t p = (do expectArg fit t (← usePlace prog true p)) := rfl
  rw [checkArg, checkExprAs_place]
  simp only [skip, pass, pure_bind, bind_assoc]

/-- Checking a place as an index of a list checks it as the argument `idx`
of `__getitem__`, which has several overloads. -/
theorem checkIndex_place (prog : Program) (u : Ty) (p : Place) :
    checkIndex prog (some (.list u)) (.place p) = inIndex (do
      expectArg (.overload "__getitem__") .int (← checkExprAs prog true (.place p))
      let _ ← mark) := by
  rw [checkIndex.eq_1, checkArg_readPlace]
  simp only [bind_assoc, pure_bind]
  rfl

/-- Checking an index of a list that is no place, literal or string checks
its value, and then that it is an `Int`. -/
theorem checkIndex_value (prog : Program) (u : Ty) {i : Expr} (place : ∀ p, i ≠ .place p)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t) :
    checkIndex prog (some (.list u)) i = inIndex (resultCopyLast i (.overload "__getitem__") .int
      (checkExprAs prog · i) (returnsRef prog i)) := by
  rw [checkIndex.eq_4 _ _ _ place list str]
  rfl

/-- A successful check of an index runs the check with the strictness of
indices about temporary origins, and then restores the strictness it found. -/
theorem inIndex_ok {α : Type} {x : CheckM α} {s s' : State} {a : α} (ok : (inIndex x).run s = .ok (a, s')) :
    ∃ mid, x.run { s with strictOrigins := s.strictIndices } = .ok (a, mid) ∧
      s' = { mid with strictOrigins := s.strictOrigins } := by
  unfold inIndex at ok
  obtain ⟨_, _, got, ok⟩ := bind_success ok
  cases got
  obtain ⟨_, _, set, ok⟩ := bind_success ok
  cases set
  obtain ⟨r, mid, run, ok⟩ := bind_success ok
  obtain ⟨_, _, set, ok⟩ := bind_success ok
  cases set
  cases ok
  exact ⟨mid, run, rfl⟩

end MojoGrimoire.Check
