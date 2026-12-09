import MojoGrimoire.Check.ElaborationDropIndexStep
import MojoGrimoire.Check.CallCases
import MojoGrimoire.Check.PlaceCases

/-!
What checking an element `xs[i]` of a list variable `xs` does, one
function of the checker at a time. The place has the type of the list's
elements, and reading it needs the whole list initialized: the checker
follows no single element. In the type and flow phases, with not every
check on, checking the place's indices is checking `i` as an index of a
list, and nothing more. A
proof elsewhere reaches these functions through the lemmas here
(ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup RootCleanup ElaborationFrame

/-- A variable has its declared type. -/
theorem placeTy_found {prog : Program} {s : State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) : (placeTy prog (.var x)).run s = .ok (v.ty, s) := by
  rw [placeTy_var, StateT.run_bind, lookup_visible x s v found]
  rfl

/-- An element `p[i]` of a place has the type of the elements of the
place's type. -/
theorem placeTy_index_of {prog : Program} {s : State} {p : Place} {t u : Ty}
    (base : (placeTy prog p).run s = .ok (t, s)) (elem : indexedOf t = .ok u) (i : Expr) :
    (placeTy prog (.index p i)).run s = .ok (u, s) := by
  rw [placeTy_index, StateT.run_bind, base]
  change (placeTy.liftM (indexedOf t)).run s = _
  rw [elem]
  rfl

/-- An element of a list variable has the type of the list's elements. -/
theorem placeTy_elem {prog : Program} {s : State} {x : Name} {v : VarState} {u : Ty}
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) (i : Expr) :
    (placeTy prog (.index (.var x) i)).run s = .ok (u, s) :=
  placeTy_index_of (list ▸ placeTy_found found) rfl i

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
  rw [lookup_visible x s v found] at look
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

/-- In the type and flow phases, with not every check on, checking the
indices of an element `x[i]` of a list variable is checking `i` as an index
of the list: when that leaves the variable `x`, the phase and whether
every check is on as they were, the subscript of the list and the test of
a constant index change nothing more. -/
theorem checkIndices_elem {prog : Program} {s s' : State} {x : Name} {v : VarState} {u : Ty} {i : Expr}
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) (phase : s.phase ≠ .inst)
    (quiet : s.allChecks = false)
    (keeps : ∀ mid, (checkIndex prog (some (.list u)) i).run s = .ok ((), mid) →
      visible x mid = visible x s ∧ mid.phase = s.phase ∧ mid.allChecks = s.allChecks)
    (ok : (checkIndices prog (.index (.var x) i)).run s = .ok ((), s')) :
    (checkIndex prog (some (.list u)) i).run s = .ok ((), s') := by
  rw [checkIndices_eq] at ok
  have ok := typed_first_ok _ _ _ _ _ ok
  rw [indicesOf_index, indicesOf_atVar] at ok
  simp only [pure_bind] at ok
  obtain ⟨b, _, base, ok⟩ := bind_success ok
  rw [operandTy_var found, list] at base
  cases base
  simp only [rejectMissingGetter_list, pure_bind] at ok
  obtain ⟨k, _, marked, ok⟩ := bind_success ok
  cases marked
  obtain ⟨_, mid, index, ok⟩ := bind_success ok
  obtain ⟨vars, phase', quiet'⟩ := keeps mid index
  have found' : visible x mid = some v := vars.trans found
  have typed : (placeTy prog (.var x)).run mid = .ok (.list u, mid) := list ▸ placeTy_found found'
  obtain ⟨_, sub, subscripted, tail⟩ := bind_success ok
  have same : sub = mid := by
    rw [subscript_def] at subscripted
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
  cases const : (constInt i).map wrap with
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

/-- A read that succeeds and keeps the state on every state can be dropped
from a sequence. -/
theorem bind_const_readonly {α β : Type} {act : CheckM α} {rest : CheckM β}
    (ro : ∀ s, ∃ a, act.run s = .ok (a, s)) : act >>= (fun _ => rest) = rest := by
  funext s
  obtain ⟨a, h⟩ := ro s
  change (act >>= fun _ => rest).run s = rest.run s
  rw [StateT.run_bind, h]
  rfl

/-- An argument that is a place, passed to a `read` parameter, is checked
by reference as an expression, and then against the parameter's type. -/
theorem checkArg_readPlace (prog : Program) (fit : Fit) (callee x : Name) (t : Ty) (load : ArgLoad) (p : Place) :
    checkArg prog fit callee ⟨.read, x, t⟩ load (.place p) = (do
      expectArg fit t (← checkExprAs prog true (.place p))
      pure ([p], ← mark)) := by
  have pass : passPlace prog fit callee .read t p = (do expectArg fit t (← usePlace prog true p)) := rfl
  rw [checkArg_place, checkExprAs_place, pass]
  have conv : (Conv.read == .mutable || Conv.read == .ref) = false := rfl
  simp only [conv, Bool.false_eq_true, ite_false, bind_assoc]

/-- Checking a place as an index of a list checks it as the argument `idx`
of `__getitem__`, which has several overloads, and puts its misfit before
its copies. -/
theorem checkIndex_place (prog : Program) (u : Ty) (p : Place) :
    checkIndex prog (some (.list u)) (.place p) = inIndex (copyLast (do
      expectArg (.overload "__getitem__") .int (← checkExprAs prog true (.place p))
      let _ ← mark)) := by
  rw [checkIndex_arg prog _ _ (.inl ⟨p, rfl⟩), copyLastIfList_list, checkArg_readPlace]
  simp only [bind_assoc]
  rfl

/-- Checking an index of a list that is no place, literal or string checks
its value, and then that it is an `Int`. -/
theorem checkIndex_value (prog : Program) (u : Ty) {i : Expr} (place : ∀ p, i ≠ .place p)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t) :
    checkIndex prog (some (.list u)) i = inIndex (resultCopyLast i (.overload "__getitem__") .int
      (checkExprAs prog · i) (returnsRef prog i)) := by
  rw [checkIndex_val prog _ i fun
    | .inl ⟨p, eq⟩ => place p eq
    | .inr (.inl ⟨t, es, eq⟩) => list t es eq
    | .inr (.inr ⟨t, eq⟩) => str t eq]
  rfl

/-- A successful check of an index runs the check in the state of an
index (`indexStateOf`), and then restores the strictness it found. -/
theorem inIndex_ok {α : Type} {x : CheckM α} {s s' : State} {a : α} (ok : (inIndex x).run s = .ok (a, s')) :
    ∃ mid, x.run (indexStateOf s) = .ok (a, mid) ∧ s' = { mid with strictOrigins := s.strictOrigins } := by
  rw [inIndex_run] at ok
  cases run : x.run (indexStateOf s) with
  | error e => rw [run] at ok; cases ok
  | ok pair =>
    rw [run] at ok
    cases ok
    exact ⟨pair.2, rfl, rfl⟩

/-- An unknown variable supplies no operand type. -/
theorem operandTy_var_missing {prog : Program} {s : State} {x : Name}
    (missing : s.vars.find? (·.name == x) = none) :
    (operandTy prog (.place (.var x))).run s = .ok (none, s) := by
  have form : (operandTy.formTy prog (.place (.var x))).run s = .error (.unknownVariable x) := by
    rw [formTy_place, StateT.run_bind, placeTy_var, StateT.run_bind, lookup_run, missing]
    rfl
  change Except.tryCatch ((operandTy.formTy prog (.place (.var x))).run s) _ = _
  rw [form]
  rfl

/-- If the indexed type is unknown, the index is checked as an integer value. -/
theorem checkIndex_none (prog : Program) (i : Expr) :
    checkIndex prog none i = inIndex (do expect .int (← checkExprAs prog false i)) := by
  cases i <;> rw [checkIndex] <;> first | rfl | (intros; contradiction)

/-- Once the indices of a missing variable's element are checked, the
element has no type, if checking its index cannot add the variable to the
scope. -/
theorem checkIndices_missing {prog : Program} {s md : State} {x : Name} {i : Expr}
    (missing : visible x s = none)
    (keeps : ∀ mid, (checkIndex prog none i).run s = .ok ((), mid) → visible x mid = none)
    (indices : (checkIndices prog (.index (.var x) i)).run s = .ok ((), md)) :
    (placeTy prog (.index (.var x) i)).run md = .error (.unknownVariable x) := by
  rw [checkIndices_eq] at indices
  have indices := typed_first_ok _ _ _ _ _ indices
  rw [indicesOf_index, indicesOf_atVar] at indices
  simp only [pure_bind] at indices
  obtain ⟨_, _, base, indices⟩ := bind_success indices
  rw [operandTy_var_missing missing] at base
  cases base
  have noGetter : rejectMissingGetter prog none = pure () := rejectMissingGetter_none prog rfl
  simp only [noGetter, pure_bind] at indices
  obtain ⟨_, _, marked, indices⟩ := bind_success indices
  cases marked
  obtain ⟨_, mid, idx, indices⟩ := bind_success indices
  have absent := keeps mid idx
  have noneAtMid : (placeTy prog (.var x)).run mid = .error (.unknownVariable x) := by
    change mid.vars.find? (·.name == x) = none at absent
    rw [placeTy_var, StateT.run_bind, lookup_run, absent]
    rfl
  obtain ⟨_, sub, subscripted, tail⟩ := bind_success indices
  have same : sub = mid := by
    rw [subscript_def] at subscripted
    obtain ⟨_, m1, un, rest⟩ := bind_success subscripted
    obtain rfl : m1 = mid := requireUnchanged_readonly prog _ _ _ _ _ un
    obtain ⟨b, m2, may, rest⟩ := bind_success rest
    obtain rfl : m2 = m1 := subscripts_readonly _ _ _ _ may
    cases b with
    | false => cases rest; rfl
    | true =>
      simp only [ite_true] at rest
      obtain ⟨_, _, ty, _⟩ := bind_success rest
      rw [noneAtMid] at ty
      contradiction
  subst same
  have same : md = sub := by
    cases const : constInt i with
    | none =>
      simp only [const] at tail
      cases tail
      rfl
    | some k =>
      simp only [const] at tail
      obtain ⟨_, _, ty, _⟩ := bind_success tail
      rw [noneAtMid] at ty
      contradiction
  subst md
  rw [placeTy_index, StateT.run_bind, noneAtMid]
  rfl

/-- A read of a missing variable's element fails if checking its index
cannot add the variable to the scope. -/
theorem elemUnknown {prog : Program} {s out : State} {x : Name} {i : Expr} {asRef t}
    (missing : visible x s = none)
    (keeps : ∀ mid, (checkIndex prog none i).run s = .ok ((), mid) → visible x mid = none)
    (ok : (checkExprAs prog asRef (.place (.index (.var x) i))).run s = .ok (t, out)) : False := by
  rw [checkExprAs_place] at ok
  obtain ⟨_, md, indices, rd⟩ := bind_success ok
  have unknown := checkIndices_missing missing keeps indices
  have impossible {u t'} : (readPlace prog (.index (.var x) i)).run md ≠ .ok (u, t') := by
    intro read
    rw [readPlace_eq] at read
    obtain ⟨_, _, typed, _⟩ := bind_success read
    rw [unknown] at typed
    contradiction
  cases asRef with
  | true => exact impossible rd
  | false =>
    rw [usePlace_false, copyPlace_eq] at rd
    obtain ⟨_, _, read, _⟩ := bind_success rd
    exact impossible read

/-- A place passed to an owned parameter is checked by value against the
parameter's type. -/
theorem checkArg_ownedPlace (prog : Program) (fit : Fit) (callee x : Name) (t : Ty) (load : ArgLoad) (p : Place) :
    checkArg prog fit callee ⟨.owned, x, t⟩ load (.place p) = (do
      expectArg fit t (← checkExprAs prog false (.place p))
      pure ([p], ← mark)) := by
  have pass : passPlace prog fit callee .owned t p = (do expectArg fit t (← usePlace prog false p)) := rfl
  rw [checkArg_place, checkExprAs_place, pass]
  have conv : (Conv.owned == .mutable || Conv.owned == .ref) = false := rfl
  simp only [conv, Bool.false_eq_true, ite_false, bind_assoc]

end MojoGrimoire.Check
