import MojoGrimoireProofs.Check.StateReads
import MojoGrimoireProofs.Check.CallCases
import MojoGrimoireProofs.Check.PlaceCases

/-!
What checking an element `xs[i]` of a list variable `xs` does, one
function of the checker at a time. The place has the type of the list's
elements, and reading it needs the whole list initialized: the checker
follows no single element. In the type and flow phases, checking the place's indices is checking `i` as an index of a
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
    (base : (placeTy prog p).run s = .ok (t, s)) (elem : elementOf prog t = .ok u) (i : Expr) :
    (placeTy prog (.index p i)).run s = .ok (u, s) := by
  rw [placeTy_index, StateT.run_bind, base]
  change (placeTy.liftM (elementOf prog t)).run s = _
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
  have form : (operandTy.formTy prog false (.place (.var x))).run s = .ok (some v.ty, s) := by
    rw [operandTy.formTy, StateT.run_bind, placeTy_found found]
    rfl
  change Except.tryCatch ((operandTy.formTy prog false (.place (.var x))).run s) _ = _
  rw [form]
  rfl

/-- Reading an element of a list variable that is no reference bound with
`ref` gives the type of the list's elements and changes nothing. On a
reachable path of the flow phase, the list is initialized. -/
theorem readPlace_elem {prog : Program} {s s' : State} {x : Name} {v : VarState} {u t : Ty} {i : Expr}
    (found : s.vars.find? (·.name == x) = some v) (notAlias : ∀ os m o e, v.access ≠ .alias os m o e)
    (notIterator : ∀ os, v.access ≠ .iteratorArray os) (list : v.ty = .list u) (ok : (readPlace prog (.index (.var x) i)).run s = .ok (t, s')) :
    t = u ∧ s' = s ∧ (s.live = true ∧ s.phase = .flow → initialized v.uninit [] = true) := by
  have same : s' = s := read_readonly prog _ s s' t ok
  unfold readPlace at ok
  obtain ⟨_, mid, typed, ok⟩ := bind_success ok
  rw [placeTy_elem found list] at typed
  cases typed
  obtain ⟨_, mid, init, ok⟩ := bind_success ok
  cases ok
  replace init := requireReadable_init (p := .index (.var x) i) found notAlias notIterator init
  refine ⟨rfl, same, fun ⟨live, flow⟩ => ?_⟩
  by_cases valid : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = true
  · exact (Bool.and_eq_true_iff.mp valid).1
  · simp only [requireInit, splitPlace, valid, Bool.false_eq_true, ite_false] at init
    unfold flowThrow flowThrowAt flowCheckAt at init
    obtain ⟨st, mid', got, init⟩ := bind_success init
    cases got
    simp [live, flow] at init
    cases init

/-- In the type and flow phases, checking the indices of an element `x[i]`
of a list variable, whose elements hold no pointer, is checking `i` as an index of the list: when that
leaves the variable `x` and the phase as they were, the subscript of the
list and the test of a constant index change nothing more. -/
theorem checkIndices_elem {prog : Program} {s s' : State} {x : Name} {v : VarState} {u : Ty} {i : Expr}
    (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u) (plain : holdsPointer u = false)
    (phase : s.phase ≠ .inst)
    (keeps : ∀ mid, (withSlotted false (checkIndex prog (some (.list u)) i)).run s = .ok ((), mid) →
      visible x mid = visible x s ∧ mid.phase = s.phase)
    (ok : (checkIndices prog (.index (.var x) i)).run s = .ok ((), s')) :
    (withSlotted false (checkIndex prog (some (.list u)) i)).run s = .ok ((), s') := by
  rw [checkIndices_eq] at ok
  obtain ⟨g, s1, tg, ok⟩ := bind_success ok
  have caught : (tryCatch (placeTy prog (.var x)) (fun _ => pure Ty.unknown) : CheckM Ty).run s =
      .ok (.list u, s) :=
    catch_ok (by rw [placeTy_found found, list])
  rw [throughGetter_index_var prog x i s caught (by simp [hasMethod]) (by simp [hasMethod])] at tg
  cases tg
  rw [indicesOf_index, indicesOf_atVar] at ok
  obtain ⟨_, _, lacked, ok⟩ := bind_success ok
  cases (rejectLackedMember_found prog typeSubscript found).symm.trans lacked
  simp only [pure_bind, Bool.not_false, ↓reduceIte] at ok
  obtain ⟨_, s2, typedRun, ok⟩ := bind_success ok
  have typedOk : ((do
      let t ← placeTy prog (.var x)
      rejectMissingGetter prog i (some t)
      checkSubscriptType prog t i (typeArg prog i)) : CheckM Unit).run s = .ok ((), s) := by
    rw [StateT.run_bind, placeTy_found found, list]
    show ((do rejectMissingGetter prog i (some (.list u)); checkSubscriptType prog (.list u) i (typeArg prog i)) :
      CheckM Unit).run s = _
    rw [rejectMissingGetter_list]
    rfl
  rw [typedOk] at typedRun
  cases typedRun
  obtain ⟨b, _, base, ok⟩ := bind_success ok
  rw [operandTy_var found, list] at base
  cases base
  simp only [rejectMissingGetter_list, pure_bind] at ok
  obtain ⟨k, _, marked, ok⟩ := bind_success ok
  cases marked
  obtain ⟨_, mid, index, ok⟩ := bind_success ok
  obtain ⟨vars, phase'⟩ := keeps mid index
  have found' : visible x mid = some v := vars.trans found
  have typed : (placeTy prog (.var x)).run mid = .ok (.list u, mid) := list ▸ placeTy_found found'
  obtain ⟨_, sub, subscripted, tail⟩ := bind_success ok
  obtain rfl : sub = mid := requireUnchanged_readonly prog _ _ _ _ _ subscripted
  suffices s' = sub by rw [this]; exact index
  have still : reachedElement prog (some (.list u)) (.var x) = pure () :=
    reachedElement_plain prog (by rintro _ ⟨⟩; exact plain) _
  rw [still, show (do checkConstantIndex prog (.var x) i (some (.list u)); pure ()) =
    checkConstantIndex prog (.var x) i (some (.list u)) from bind_pure _] at tail
  unfold checkConstantIndex at tail
  have silent (err : CheckError) : (instRecord (.fail err)).run sub = .ok ((), sub) := by
    have notInst : (sub.phase == .inst) = false := by
      rw [phase']
      cases h : s.phase <;> first | rfl | exact absurd h phase
    have atState : (get : CheckM State).run sub = .ok (sub, sub) := rfl
    unfold instRecord
    rw [StateT.run_bind, atState]
    simp only [bind, Except.bind, notInst, Bool.false_eq_true, ite_false]
    rfl
  cases const : (constInt i).map wrap with
  | none =>
    simp only [const] at tail
    cases tail
    rfl
  | some k =>
    simp only [const] at tail
    by_cases negative : k < 0
    · simp only [negative, ite_true] at tail
      obtain ⟨_, m1, ty, tail⟩ := bind_success tail
      cases ty
      obtain ⟨_, m2, rec, tail⟩ := bind_success tail
      change (instRecord _).run sub = _ at rec
      rw [silent] at rec
      cases rec
      cases tail
      rfl
    · simp only [negative, ite_false] at tail
      cases tail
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

/-- An argument that is a place, passed by value or to a `read` parameter,
has its indices checked, is then read against the parameter's type, and is
read late from where it is. -/
theorem checkArg_placeValue (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (p : Place)
    (rest : Option (CheckError → CheckM Unit)) (value : (prm.conv == .mutable || prm.conv == .ref) = false)
    (literal : literalOnly callee prm = false) :
    checkArg prog fit callee prm load (.place p) rest = (do
      elementOwn callee load rest (checkIndices prog p)
      deferMatch? rest (discard (typeArg prog (.place p))) (do
        passPlace prog fit callee prm.conv prm.ty p
        pure (← lateLocs prog (.place p), ← mark))) := by
  rw [checkArg_placeNow _ _ _ _ _ _ _ (.inl (Bool.or_eq_false_iff.mp value).1), passPlaceArg_value _ _ _ _ _ value]
  simp only [literal, Bool.false_eq_true, ite_false]

/-- An argument that is a place, passed to a `read` parameter with nothing
after it, is checked by reference as an expression, and then against the
parameter's type. -/
theorem checkArg_readPlace (prog : Program) (fit : Fit) (callee x : Name) (t : Ty) (load : ArgLoad) (p : Place)
    (literal : literalOnly callee ⟨.read, x, t⟩ = false) :
    checkArg prog fit callee ⟨.read, x, t⟩ load (.place p) none = (do
      elementOwn callee load none (checkIndices prog p)
      expectArg fit t (← readPassed prog callee p)
      pure (← lateLocs prog (.place p), ← mark)) := by
  have pass : passPlace prog fit callee .read t p = (do expectArg fit t (← readPassed prog callee p)) := rfl
  rw [checkArg_placeValue _ _ _ _ _ _ _ rfl literal]
  simp only [deferMatch?, pass, bind_assoc]

/-- A list's `__getitem__` has several overloads. -/
theorem callFit_getitem (u : Ty) : callFit (.list u) "__getitem__" = .overload "__getitem__" := by
  have getter : getterName "__getitem__" = "__getitem__" := by decide
  simp [callFit, overloaded, getter]

/-- `__getitem__` takes no literal only: it is no method of text. -/
theorem literalOnly_getitem (prm : Param) : literalOnly "__getitem__" prm = false := by
  have notText (pre : String) (h : ¬ pre.toList <+: "__getitem__".toList) :
      ("__getitem__" : String).startsWith pre = false :=
    Bool.eq_false_iff.mpr fun starts => h (String.startsWith_string_iff.mp starts)
  have text : stringMethod "__getitem__" = none := by
    simp only [stringMethod, notText "$String" (by decide), Bool.not_false, ite_true]
  simp [literalOnly, stringOp, text]

/-- An index is no element of a literal: its errors are not marked. -/
theorem elementOwn_getitem {α : Type} (load : ArgLoad) (rest : Option (CheckError → CheckM Unit)) (x : CheckM α) :
    elementOwn "__getitem__" load rest x = x := by
  have other : elementCallee "__getitem__" = false := by decide
  simp only [elementOwn, isElement, other, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- Checking a place as an index of a list checks it as the argument `idx`
of `__getitem__`, which has several overloads, and orders its errors
(`indexOrder`). -/
theorem checkIndex_place (prog : Program) (u : Ty) (p : Place) :
    checkIndex prog (some (.list u)) (.place p) = indexOrder prog (some (.list u)) (.place p) (pure ()) (do
      checkIndices prog p
      expectArg (.overload "__getitem__") .int (← readPassed prog "__getitem__" p)
      let _ ← lateLocs prog (.place p)
      let _ ← mark) := by
  have literal : literalArgs prog (.place p) false = pure () := by
    rw [literalArgs]
    · rfl
    · intros; contradiction
  rw [checkIndex.eq_def, literal]
  unfold indexCheck
  dsimp only [Option.elim]
  rw [callFit_getitem]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [checkArg_readPlace _ _ _ _ _ _ _ (literalOnly_getitem _), elementOwn_getitem]
  simp only [bind_assoc]
  rfl

/-- Checking an index of a list that is no place, literal or string checks
its value, and then that it is an `Int`. -/
theorem checkIndex_value (prog : Program) (u : Ty) {i : Expr} (place : ∀ p, i ≠ .place p)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ t, i ≠ .str t) :
    checkIndex prog (some (.list u)) i = resultCopyLast i (.overload "__getitem__") .int
      (checkExprAs prog · i) (returnsRef prog i) := by
  cases i
  case place p => exact absurd rfl (place p)
  case list t es => exact absurd rfl (list t es)
  case str t => exact absurd rfl (str t)
  all_goals
    rw [checkIndex.eq_def]
    unfold indexCheck
    dsimp only [Option.elim]
    rw [callFit_getitem]
    simp only [Bool.false_eq_true, ite_false]

/-- An unknown variable supplies no operand type. -/
theorem operandTy_var_missing {prog : Program} {s : State} {x : Name}
    (missing : s.vars.find? (·.name == x) = none) :
    (operandTy prog (.place (.var x))).run s = .ok (none, s) := by
  have form : (operandTy.formTy prog false (.place (.var x))).run s = .error (unknownName x) := by
    rw [formTy_place prog false, StateT.run_bind, placeTy_var, StateT.run_bind, lookup_run, missing]
    rfl
  change Except.tryCatch ((operandTy.formTy prog false (.place (.var x))).run s) _ = _
  rw [form]
  rfl

/-- If the indexed type is unknown, an index that is no place is checked as an integer value. -/
theorem checkIndex_none (prog : Program) (i : Expr) (place : ∀ p, i ≠ .place p) (list : ∀ t es, i ≠ .list t es) :
    checkIndex prog none i = placeCopyLast i (checkExprAs prog · i) := by
  cases i
  case place p => exact absurd rfl (place p)
  case list t es => exact absurd rfl (list t es)
  all_goals rw [checkIndex.eq_def]; rfl

/-- Checking the indices of a missing variable's element fails: the
variable is typed before its index. -/
theorem checkIndices_missing {prog : Program} {s md : State} {x : Name} {i : Expr}
    (missing : visible x s = none)
    (indices : (checkIndices prog (.index (.var x) i)).run s = .ok ((), md)) : False := by
  change s.vars.find? (·.name == x) = none at missing
  rw [checkIndices_eq] at indices
  obtain ⟨g, s1, tg, indices⟩ := bind_success indices
  have fails : (placeTy prog (.var x)).run s = .error (unknownName x) := by
    rw [placeTy_var, StateT.run_bind, lookup_run, missing]
    rfl
  have caught : (tryCatch (placeTy prog (.var x)) (fun _ => pure Ty.unknown) : CheckM Ty).run s =
      .ok (.unknown, s) := by
    rw [try_fails _ _ _ _ fails]; rfl
  rw [throughGetter_index_var prog x i s caught rfl rfl] at tg
  cases tg
  rw [indicesOf_index, indicesOf_atVar] at indices
  obtain ⟨_, _, lacked, indices⟩ := bind_success indices
  obtain ⟨_, bad⟩ | same := rejectLackedMember_cases prog _ x typeSubscript
  · cases bad.symm.trans lacked
  cases same.symm.trans lacked
  simp only [pure_bind, Bool.not_false, ↓reduceIte] at indices
  obtain ⟨_, _, typedRun, _⟩ := bind_success indices
  rw [StateT.run_bind, fails] at typedRun
  contradiction

/-- A read of a missing variable's element fails: its indices fail
(`checkIndices_missing`). -/
theorem elemUnknown {prog : Program} {s out : State} {x : Name} {i : Expr} {asRef t}
    (missing : visible x s = none)
    (ok : (checkExprAs prog asRef (.place (.index (.var x) i))).run s = .ok (t, out)) : False := by
  rw [checkExprAs_place] at ok
  obtain ⟨_, _, indices, _⟩ := bind_success ok
  exact checkIndices_missing missing indices

/-- A place passed to an owned parameter with nothing after it has its indices
checked, and is then copied against the parameter's type. -/
theorem checkArg_ownedPlace (prog : Program) (fit : Fit) {callee : Name} (other : isCopyMaker callee = false)
    (x : Name) (t : Ty) (load : ArgLoad) (p : Place)
    (literal : literalOnly callee ⟨.owned, x, t⟩ = false) :
    checkArg prog fit callee ⟨.owned, x, t⟩ load (.place p) none = (do
      elementOwn callee load none (checkIndices prog p)
      expectArg fit t (← usePlace prog false p)
      pure (← lateLocs prog (.place p), ← mark)) := by
  have pass : passPlace prog fit callee .owned t p = (do expectArg fit t (← usePlace prog false p)) := by
    rw [passPlace, other]; rfl
  rw [checkArg_placeValue _ _ _ _ _ _ _ rfl literal]
  simp only [deferMatch?, pass, bind_assoc]

end MojoGrimoire.Check
