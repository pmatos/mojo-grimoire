import MojoGrimoireProofs.Soundness.ScalarRead
import MojoGrimoireProofs.Check.PlaceCases
import MojoGrimoireProofs.Check.RefWrites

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

/-- The mode of a state does not depend on the changes it records. -/
theorem ScalarMode.changes {s : Check.State} (mode : ScalarMode s) (c : List Shape) :
    ScalarMode {s with changes := c} :=
  ⟨mode.phase, mode.quiet⟩

/-- A reference bound with `ref` of a checked function whose list
variables are `L`, whose references are `R` and whose struct parameters
are `P`: a name of `R`, of neither a list variable nor a struct parameter,
an `Int` or a `Bool`, pointing into a whole variable, and never into a
temporary. -/
def RefLocal (L R : List Name) (P : List (Name × Ty)) (v : VarState) : Prop :=
  v.name ∈ R ∧ v.name ∉ L ∧ P.lookup v.name = none ∧ (v.ty = .int ∨ v.ty = .bool) ∧
    ∃ y m sub, v.access = .alias [.var y] m sub false

/-- The variables of a checked function whose list variables are `L`,
whose references are `R` and whose struct parameters are `P`: each is a
reference of `R` or held as a scalar variable is, named by no reference.
One that `P` does not name is an `Int` or a `Bool` unless `L` names it, and
then a list of either; one that `P` names is a `read` parameter of the
struct type that `P` gives it. -/
def LocalVars (L R : List Name) (P : List (Name × Ty)) (vars : List VarState) : Prop :=
  ∀ v ∈ vars, (ScalarAccess v.access ∧ v.name ∉ R ∧
    (P.lookup v.name = none ∧ (v.name ∉ L ∧ (v.ty = .int ∨ v.ty = .bool) ∨
      v.name ∈ L ∧ ∃ u, v.ty = .list u ∧ (u = .int ∨ u = .bool)) ∨
    P.lookup v.name = some v.ty ∧ v.access = .readOnly ∧ ∃ S, v.ty = .struct S)) ∨
  RefLocal L R P v

/-- A variable that is no reference, or a reference into one whole
variable that may point into no temporary. -/
def VarShape (a : Access) : Prop :=
  ScalarAccess a ∨ ∃ z m sub, a = .alias [.var z] m sub false

/-- A variable of the function's frame is no reference, or a reference
into one whole variable that may point into no temporary. -/
theorem LocalVars.shape {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) : VarShape v.access := by
  rcases h v mem with ⟨access, -⟩ | ⟨-, -, -, -, z, m, sub, access⟩
  · exact .inl access
  · exact .inr ⟨z, m, sub, access⟩

/-- A variable that no reference names is held as a scalar variable is. -/
theorem LocalVars.access {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) (notR : v.name ∉ R) :
    ScalarAccess v.access := by
  rcases h v mem with ⟨access, -⟩ | ⟨inR, -⟩
  · exact access
  · exact absurd inR notR

/-- A variable of neither type `Int` nor `Bool` is no reference. -/
theorem LocalVars.notScalarAccess {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) (ty : v.ty ≠ .int ∧ v.ty ≠ .bool) :
    ScalarAccess v.access := by
  rcases h v mem with ⟨access, -⟩ | ⟨-, -, -, scalar, -⟩
  · exact access
  · rcases scalar with e | e
    · exact absurd e ty.1
    · exact absurd e ty.2

/-- A variable that neither the list variables, the references nor the
struct parameters name is a scalar. -/
theorem LocalVars.scalar {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) (out : v.name ∉ L) (notR : v.name ∉ R)
    (notP : P.lookup v.name = none) : ScalarAccess v.access ∧ (v.ty = .int ∨ v.ty = .bool) := by
  rcases h v mem with ⟨access, -, ⟨-, ⟨-, ty⟩ | ⟨inL, -⟩⟩ | ⟨inP, -⟩⟩ | ⟨inR, -⟩
  · exact ⟨access, ty⟩
  · exact absurd inL out
  · rw [notP] at inP; cases inP
  · exact absurd inR notR

/-- A variable that the list names name and has no struct parameter's
name is a list of scalars. -/
theorem LocalVars.list {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) (inL : v.name ∈ L)
    (notP : P.lookup v.name = none) :
    ScalarAccess v.access ∧ ∃ u, v.ty = .list u ∧ (u = .int ∨ u = .bool) := by
  rcases h v mem with ⟨access, -, ⟨-, ⟨out, -⟩ | ⟨-, elem⟩⟩ | ⟨named, -⟩⟩ | ⟨-, out, -⟩
  · exact absurd inL out
  · exact ⟨access, elem⟩
  · rw [notP] at named; cases named
  · exact absurd inL out

/-- A variable is a scalar, a list or a struct. -/
theorem LocalVars.ty {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) :
    (v.ty = .int ∨ v.ty = .bool) ∨ (∃ u, v.ty = .list u) ∨ ∃ S, v.ty = .struct S := by
  rcases h v mem with ⟨-, -, ⟨-, ⟨-, ty⟩ | ⟨-, u, ty, -⟩⟩ | ⟨-, -, S, ty⟩⟩ | ⟨-, -, -, ty, -⟩
  · exact .inl ty
  · exact .inr (.inl ⟨u, ty⟩)
  · exact .inr (.inr ⟨S, ty⟩)
  · exact .inl ty

/-- A variable that the struct parameters name is a `read` parameter of
the struct type they give it. -/
theorem LocalVars.struct {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) {t : Ty} (inP : P.lookup v.name = some t) :
    v.ty = t ∧ v.access = .readOnly ∧ ∃ S, v.ty = .struct S := by
  rcases h v mem with ⟨-, -, ⟨none, -⟩ | ⟨named, ro, S, ty⟩⟩ | ⟨-, -, none, -⟩
  · rw [none] at inP; cases inP
  · rw [named] at inP
    exact ⟨Option.some.inj inP, ro, S, ty⟩
  · rw [none] at inP; cases inP

/-- Every reference among the variables points into a whole variable. -/
theorem LocalVars.varOrigins {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) : Check.RefFacts.VarOrigins vars := by
  intro v mem os m sub tmp access o mem'
  rcases h v mem with ⟨scalar, -⟩ | ⟨-, -, -, -, y, m', sub', alias⟩
  · rcases scalar with h | h | h <;> rw [h] at access <;> cases access
  · rw [alias, Check.Access.alias.injEq] at access
    rw [← access.1, List.mem_singleton] at mem'
    exact ⟨y, mem'⟩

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
    checkIndices prog (.var x) = pure () :=
  Check.checkIndices_var prog x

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

/-- Reading a variable that is not a reference bound with `ref` requires
its initialization and gives its type. -/
theorem readPlace_access {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) :
    (readPlace prog (.var x)).run s = (requireInit v (.var x) >>= fun _ => pure v.ty).run s := by
  unfold readPlace
  rw [bindOk _ (typeOf_var found)]
  simp only [splitPlace]
  rw [bindOk _ (lookup_found found)]
  rcases access with h | h | h <;> rw [h] <;> rfl

theorem readPlace_scalar {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (valid : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = true) :
    (readPlace prog (.var x)).run s = .ok (v.ty, s) := by
  rw [readPlace_access found access]
  simp only [requireInit, splitPlace, valid, ite_true]
  rfl

theorem readPlace_unreadable {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (phase : s.phase = .flow) (reachable : s.live = true)
    (invalid : (initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·)) = false) :
    (readPlace prog (.var x)).run s = .error (.uninitializedUse (.var x)) := by
  rw [readPlace_access found access]
  simp only [requireInit, splitPlace, invalid, Bool.false_eq_true, ite_false]
  have atState : (getThe State : CheckM State) s = .ok (s, s) := rfl
  simp [flowThrow, flowThrowAt, flowCheckAt, bind, StateT.bind, StateT.run, get, atState,
    Except.bind, reachable, phase]
  rfl

theorem implicitScalar {prog : Program} {s : Check.State} {t : Ty}
    (scalar : t = .int ∨ t = .bool) : (requireImplicitCopy prog t).run s = .ok ((), s) := by
  have atState : (getThe State : CheckM State) s = .ok (s, s) := rfl
  rcases scalar with h | h <;> subst t <;>
    simp [requireImplicitCopy, bind, StateT.bind, StateT.run, get, atState, Except.bind, copyingOf]
    <;> rfl

/-- Where the checker does not validate ownership, reading a scalar
variable succeeds whatever its initialization, and changes nothing. -/
theorem readPlace_loose {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (mode : ScalarMode s) (loose : ¬ Strict s) :
    (readPlace prog (.var x)).run s = .ok (v.ty, s) := by
  rw [readPlace_access found access]
  cases valid : initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·) with
  | true =>
    simp only [requireInit, splitPlace, valid, ite_true]
    rfl
  | false =>
    simp only [requireInit, splitPlace, valid, Bool.false_eq_true, ite_false, flowThrow, flowThrowAt]
    rw [bindOk _ (flowCheckAt_loose mode loose .uses _)]
    rfl

end ScalarCheck

open ScalarCheck

/-- A successful read of a scalar variable gives its type and keeps
the state. Where the checker validates ownership, it is initialized. -/
theorem readPlaceAs {prog : Program} {s s' : Check.State} {x : Name} {v : VarState} {t : Ty}
    (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (ok : (readPlace prog (.var x)).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ (Strict s → initialized v.uninit [] = true) := by
  by_cases strict : Strict s
  · cases valid : initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·) with
    | false =>
      rw [readPlace_unreadable found access strict.2 strict.1 valid] at ok
      contradiction
    | true =>
      rw [readPlace_scalar found access valid] at ok
      cases ok
      exact ⟨rfl, rfl, fun _ => (Bool.and_eq_true_iff.mp valid).1⟩
  · rw [readPlace_loose found access mode strict] at ok
    cases ok
    exact ⟨rfl, rfl, fun h => absurd h strict⟩

/-- A successful check of a scalar variable in either phase gives
its declared type and leaves the state unchanged. Where the checker
validates ownership, the variable is initialized. -/
theorem checkedVariableAs {prog : Program} {s s' : Check.State} {x : Name} {v : VarState}
    {asRef : Bool} {t : Ty} (mode : ScalarMode s)
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (scalar : v.ty = .int ∨ v.ty = .bool)
    (check : (checkExprAs prog asRef (.place (.var x))).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ (Strict s → initialized v.uninit [] = true) := by
  simp only [checkExprAs, indicesOf_var, pure_bind, usePlace] at check
  cases asRef with
  | true => exact readPlaceAs mode found access check
  | false =>
    change (copyPlace prog (.var x)).run s = _ at check
    unfold copyPlace at check
    cases read : (readPlace prog (.var x)).run s with
    | error e => rw [bindError _ read] at check; contradiction
    | ok pair =>
      obtain ⟨u, mid⟩ := pair
      obtain ⟨rfl, rfl, init⟩ := readPlaceAs mode found access read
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

end MojoGrimoire.Soundness
