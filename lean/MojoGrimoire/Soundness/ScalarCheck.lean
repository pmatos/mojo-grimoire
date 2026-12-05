import MojoGrimoire.Soundness.ScalarRead

/-!
The initialization and type facts supplied by the actual flow-phase check
of a scalar variable. The same check in the type phase, or in code after a
`return`, gives the variable's type without its initialization.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The checker validates ownership at this point: it is reachable, in
the flow phase. -/
def Strict (s : Check.State) : Prop := s.live = true ∧ s.phase = .flow

/-- A state of the ordinary type or flow phase, with no check forced on. -/
structure ScalarMode (s : Check.State) : Prop where
  phase : s.phase = .flow ∨ s.phase = .type
  quiet : s.allChecks = false

namespace ScalarCheck

/-- Where the checker does not validate ownership, a flow check is skipped. -/
theorem flowCheckAt_loose {s : Check.State} (mode : ScalarMode s) (loose : ¬ Strict s)
    (k : Stage) (check : CheckM Unit) : (flowCheckAt k check).run s = .ok ((), s) := by
  have skip : (s.live && (s.phase == .flow || s.allChecks) && (k == .uses || s.stage == .ends)) = false := by
    cases live : s.live with
    | false => rfl
    | true =>
      rcases mode.phase with h | h
      · exact absurd ⟨live, h⟩ loose
      · rw [h, mode.quiet]; rfl
  change (if (s.live && (s.phase == .flow || s.allChecks) && (k == .uses || s.stage == .ends)) = true
    then check else pure ()).run s = _
  rw [skip]
  rfl

theorem indicesOf_var (prog : Program) (x : Name) :
    checkIndices prog (.var x) = pure () := by
  rw [checkIndices, indicesOf]
  rfl

theorem bindOk {α β : Type} {x : CheckM α} {s s' : Check.State} {a : α}
    (f : α → CheckM β) (h : x.run s = .ok (a, s')) :
    (x >>= f).run s = (f a).run s' := by
  change (x s).bind _ = _
  change x s = _ at h
  rw [h]
  rfl

theorem bindError {α β : Type} {x : CheckM α} {s : Check.State} {e : CheckError}
    (f : α → CheckM β) (h : x.run s = .error e) :
    (x >>= f).run s = .error e := by
  change (x s).bind _ = _
  change x s = _ at h
  rw [h]
  rfl

theorem lookup_found {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) :
    (Check.lookup x).run s = .ok (v, s) := by
  have found' : (findVar x).run s = .ok (some v, s) := by
    change Except.ok (ε := CheckError) (s.vars.find? (·.name == x), s) = _
    rw [found]
  unfold Check.lookup
  rw [bindOk _ found']
  rfl

theorem typeOf_var {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) :
    (Check.placeTy prog (.var x)).run s = .ok (v.ty, s) := by
  rw [Check.placeTy, bindOk _ (lookup_found found)]
  rfl

theorem readPlace_owned {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (valid : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = true) :
    (readPlace prog (.var x)).run s = .ok (v.ty, s) := by
  unfold readPlace
  rw [bindOk _ (typeOf_var found)]
  simp only [splitPlace]
  rw [bindOk _ (lookup_found found)]
  rw [owned]
  simp only [requireInit, splitPlace, valid, ite_true]
  rfl

theorem readPlace_unreadable {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (phase : s.phase = .flow) (reachable : s.live = true)
    (invalid : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = false) :
    (readPlace prog (.var x)).run s = .error (.uninitializedUse (.var x)) := by
  unfold readPlace
  rw [bindOk _ (typeOf_var found)]
  simp only [splitPlace]
  rw [bindOk _ (lookup_found found)]
  rw [owned]
  simp only [requireInit, splitPlace, invalid, Bool.false_eq_true, ite_false]
  have atState : (getThe State : CheckM State) s = .ok (s, s) := rfl
  simp [flowThrow, flowThrowAt, flowCheckAt, bind, StateT.bind, StateT.run, get, atState,
    Except.bind, reachable, phase]
  rfl

theorem usePlace_unreadable {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (phase : s.phase = .flow) (reachable : s.live = true)
    (invalid : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = false) (asRef : Bool) :
    (checkExprAs prog asRef (.place (.var x))).run s = .error (.uninitializedUse (.var x)) := by
  simp only [checkExprAs, indicesOf_var, pure_bind, usePlace]
  cases asRef with
  | true => exact readPlace_unreadable found owned phase reachable invalid
  | false =>
    change (copyPlace prog (.var x)).run s = _
    unfold copyPlace
    exact bindError _ (readPlace_unreadable found owned phase reachable invalid)

theorem implicitScalar {prog : Program} {s : Check.State} {t : Ty}
    (scalar : t = .int ∨ t = .bool) : (requireImplicitCopy prog t).run s = .ok ((), s) := by
  have atState : (getThe State : CheckM State) s = .ok (s, s) := rfl
  rcases scalar with h | h <;> subst t <;>
    simp [requireImplicitCopy, bind, StateT.bind, StateT.run, get, atState, Except.bind, copyingOf]
    <;> rfl

/-- Where the checker does not validate ownership, reading an owned scalar
variable succeeds whatever its initialization, and changes nothing. -/
theorem readPlace_loose {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (mode : ScalarMode s) (loose : ¬ Strict s) :
    (readPlace prog (.var x)).run s = .ok (v.ty, s) := by
  unfold readPlace
  rw [bindOk _ (typeOf_var found)]
  simp only [splitPlace]
  rw [bindOk _ (lookup_found found)]
  rw [owned]
  cases valid : initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·) with
  | true =>
    simp only [requireInit, splitPlace, valid, ite_true]
    rfl
  | false =>
    simp only [requireInit, splitPlace, valid, Bool.false_eq_true, ite_false, flowThrow, flowThrowAt]
    rw [bindOk _ (flowCheckAt_loose mode loose .uses _)]
    rfl

theorem usePlace_readable {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (scalar : v.ty = .int ∨ v.ty = .bool)
    (valid : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = true)
    (asRef : Bool) : (checkExprAs prog asRef (.place (.var x))).run s = .ok (v.ty, s) := by
  simp only [checkExprAs, indicesOf_var, pure_bind, usePlace]
  cases asRef with
  | true => exact readPlace_owned found owned valid
  | false =>
    change (copyPlace prog (.var x)).run s = _
    unfold copyPlace
    rw [bindOk _ (readPlace_owned found owned valid)]
    rw [bindOk _ (implicitScalar scalar)]
    rfl

end ScalarCheck

open ScalarCheck

/-- A successful flow check of an owned scalar variable gives its declared
type, leaves the state unchanged, and certifies the variable is initialized. -/
theorem checkedVariable {prog : Program} {s s' : Check.State} {x : Name} {v : VarState}
    {asRef : Bool} {t : Ty} (phase : s.phase = .flow) (reachable : s.live = true)
    (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (scalar : v.ty = .int ∨ v.ty = .bool)
    (check : (checkExprAs prog asRef (.place (.var x))).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ initialized v.uninit [] = true := by
  cases valid : initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·) with
  | false =>
    rw [usePlace_unreadable found owned phase reachable valid] at check
    contradiction
  | true =>
    rw [usePlace_readable found owned scalar valid] at check
    cases check
    exact ⟨rfl, rfl, (Bool.and_eq_true_iff.mp valid).1⟩

/-- A successful read of an owned scalar variable gives its type and keeps
the state. Where the checker validates ownership, it is initialized. -/
theorem readPlaceAs {prog : Program} {s s' : Check.State} {x : Name} {v : VarState} {t : Ty}
    (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (ok : (readPlace prog (.var x)).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ (Strict s → initialized v.uninit [] = true) := by
  by_cases strict : Strict s
  · cases valid : initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·) with
    | false =>
      rw [readPlace_unreadable found owned strict.2 strict.1 valid] at ok
      contradiction
    | true =>
      rw [readPlace_owned found owned valid] at ok
      cases ok
      exact ⟨rfl, rfl, fun _ => (Bool.and_eq_true_iff.mp valid).1⟩
  · rw [readPlace_loose found owned mode strict] at ok
    cases ok
    exact ⟨rfl, rfl, fun h => absurd h strict⟩

/-- A successful check of an owned scalar variable in either phase gives
its declared type and leaves the state unchanged. Where the checker
validates ownership, the variable is initialized. -/
theorem checkedVariableAs {prog : Program} {s s' : Check.State} {x : Name} {v : VarState}
    {asRef : Bool} {t : Ty} (mode : ScalarMode s)
    (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (scalar : v.ty = .int ∨ v.ty = .bool)
    (check : (checkExprAs prog asRef (.place (.var x))).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ (Strict s → initialized v.uninit [] = true) := by
  simp only [checkExprAs, indicesOf_var, pure_bind, usePlace] at check
  cases asRef with
  | true => exact readPlaceAs mode found owned check
  | false =>
    change (copyPlace prog (.var x)).run s = _ at check
    unfold copyPlace at check
    cases read : (readPlace prog (.var x)).run s with
    | error e => rw [bindError _ read] at check; contradiction
    | ok pair =>
      obtain ⟨u, mid⟩ := pair
      obtain ⟨rfl, rfl, init⟩ := readPlaceAs mode found owned read
      rw [bindOk _ read, bindOk _ (implicitScalar scalar)] at check
      cases check
      exact ⟨rfl, rfl, init⟩

/-- The checker rejects a variable with no binding in its frame. -/
theorem unknownVariable {prog : Program} {s : Check.State} {x : Name}
    (unknown : s.vars.find? (·.name == x) = none) (asRef : Bool) :
    (checkExprAs prog asRef (.place (.var x))).run s = .error (.unknownVariable x) := by
  have found : (findVar x).run s = .ok (none, s) := by
    change Except.ok (ε := CheckError) (s.vars.find? (·.name == x), s) = _
    rw [unknown]
  have noVar : (Check.lookup x).run s = .error (.unknownVariable x) := by
    unfold Check.lookup
    rw [bindOk _ found]
    rfl
  have noTy : (Check.placeTy prog (.var x)).run s = .error (.unknownVariable x) := by
    rw [Check.placeTy]
    exact bindError _ noVar
  have noRead : (readPlace prog (.var x)).run s = .error (.unknownVariable x) := by
    unfold readPlace
    exact bindError _ noTy
  simp only [checkExprAs, indicesOf_var, pure_bind, usePlace]
  cases asRef with
  | true => exact noRead
  | false =>
    change (copyPlace prog (.var x)).run s = _
    unfold copyPlace
    exact bindError _ noRead

/-- A variable accepted by the executable flow checker evaluates at its
inferred type. This includes both location and copy checking modes. -/
theorem evalCheckedVariable {prog live s env m}
    (agree : FrameAgrees prog live s env m)
    (locals : ∀ v ∈ s.vars, v.access = .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (phase : s.phase = .flow) (reachable : s.live = true) {x : Name} (use : live x [])
    {asRef t s'} (check : (checkExprAs prog asRef (.place (.var x))).run s = .ok (t, s'))
    (fuel : Nat) :
    s' = s ∧ ∃ w, ScalarValue t w ∧ ReadsAs (evalExpr prog fuel env (.place (.var x))) m w := by
  cases found : s.vars.find? (·.name == x) with
  | none => rw [unknownVariable found] at check; contradiction
  | some v =>
    have mem := List.mem_of_find?_eq_some found
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨owned, scalar⟩ := locals v mem
    obtain ⟨type, state, init⟩ := checkedVariable phase reachable found owned scalar check
    subst x
    subst t
    exact ⟨state, readVariable agree mem use scalar init fuel⟩

end MojoGrimoire.Soundness
