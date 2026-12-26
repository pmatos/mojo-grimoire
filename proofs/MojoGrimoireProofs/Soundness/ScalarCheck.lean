import MojoGrimoireProofs.Check.ErrorEdges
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

/-- What the checker holds of the errors that leave a statement: whether one
could have left it so far, the clauses around it that would handle one, the type
of the last one, and whether the statement is in a handler that none reaches. -/
abbrev errorEdges (s : Check.State) : Bool × List Clause × Ty × Bool := (s.raising, s.tries, s.errorKind, s.phantom)

/-- The parts of what the checker holds of errors where none could have left the
statement, no `try` is around it, and it is in no handler. -/
theorem errorEdges_quiet {s : Check.State} (h : errorEdges s = (false, [], builtinErrorType, false)) :
    s.raising = false ∧ s.tries = [] ∧ s.errorKind = builtinErrorType ∧ s.phantom = false := by
  simpa using h

/-- A state of the ordinary type or flow phase, where no error could have left
the statement so far, and no clause of a `try` is around it. -/
structure ScalarMode (s : Check.State) : Prop where
  phase : s.phase = .flow ∨ s.phase = .type
  quiet : errorEdges s = (false, [], builtinErrorType, false)

/-- The mode of a state does not depend on the changes it records. -/
theorem ScalarMode.changes {s : Check.State} (mode : ScalarMode s) (c : ChangeLog) :
    ScalarMode {s with changes := c} :=
  ⟨mode.phase, mode.quiet⟩

/-- A state from which a literal condition rules an edge out is in the same
mode. -/
theorem ScalarMode.taken {s : Check.State} (mode : ScalarMode s) (c : Expr) (b : Bool) :
    ScalarMode (s.taken c b) :=
  ⟨mode.phase, mode.quiet⟩

/-- The checker still validates ownership on an edge that can be taken. -/
theorem Strict.taken {s : Check.State} (strict : Strict s) {c : Expr} {b : Bool} (taken : canTake c b = true) :
    Strict (s.taken c b) :=
  ⟨by simp [State.taken, strict.1, taken], strict.2⟩

/-- A reference bound with `ref` of a checked function whose list
variables are `L`, whose references are `R` and whose struct parameters
are `P`: a name of `R`, of neither a list variable nor a struct parameter,
an `Int` or a `Bool`, pointing into a whole variable, and never into a
temporary. -/
def RefLocal (L R : List Name) (P : List (Name × Ty)) (v : VarState) : Prop :=
  v.name ∈ R ∧ v.name ∉ L ∧ P.lookup v.name = none ∧ (v.ty = .int ∨ v.ty = .bool) ∧
    ∃ y ss m, v.access = .alias [.var y] ss m false ∧ ss = [(y, [])]

/-- The variables of a checked function whose list variables are `L`,
whose references are `R` and whose struct parameters are `P`: each is a
reference of `R` or held as a scalar variable is, named by no reference.
One that `P` does not name is an `Int` or a `Bool` unless `L` names it, and
then a list of either; one that `P` names is a `read` parameter of the
struct type that `P` gives it, which names no origins. -/
def LocalVars (L R : List Name) (P : List (Name × Ty)) (vars : List VarState) : Prop :=
  ∀ v ∈ vars, (ScalarAccess v.access ∧ v.name ∉ R ∧
    (P.lookup v.name = none ∧ (v.name ∉ L ∧ (v.ty = .int ∨ v.ty = .bool) ∨
      v.name ∈ L ∧ ∃ u, v.ty = .list u ∧ (u = .int ∨ u = .bool)) ∨
    P.lookup v.name = some v.ty ∧ v.access = .readOnly ∧ ∃ S, v.ty = .struct S ∧ S.endsWith "}" = false)) ∨
  RefLocal L R P v

/-- A variable that is no reference, or a reference into one whole
variable that may point into no temporary. -/
def VarShape (a : Access) : Prop :=
  ScalarAccess a ∨ ∃ z ss m, a = .alias [.var z] ss m false

/-- A variable of the function's frame is no reference, or a reference
into one whole variable that may point into no temporary. -/
theorem LocalVars.shape {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) : VarShape v.access := by
  rcases h v mem with ⟨access, -⟩ | ⟨-, -, -, -, z, ss, m, access, -⟩
  · exact .inl access
  · exact .inr ⟨z, ss, m, access⟩

/-- The elements of a list variable are scalars, whatever names the variable. -/
theorem LocalVars.listScalar {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) {u : Ty} (list : v.ty = .list u) :
    u = .int ∨ u = .bool := by
  rcases h v mem with ⟨-, -, ⟨-, ⟨-, scalar⟩ | ⟨-, w, ty, elem⟩⟩ | ⟨-, -, S, ty, -⟩⟩ | ⟨-, -, -, scalar, -⟩
  · rcases scalar with ty | ty <;> cases ty.symm.trans list
  · cases ty.symm.trans list
    exact elem
  · cases ty.symm.trans list
  · rcases scalar with ty | ty <;> cases ty.symm.trans list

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
  rcases h v mem with ⟨-, -, ⟨-, ⟨-, ty⟩ | ⟨-, u, ty, -⟩⟩ | ⟨-, -, S, ty, -⟩⟩ | ⟨-, -, -, ty, -⟩
  · exact .inl ty
  · exact .inr (.inl ⟨u, ty⟩)
  · exact .inr (.inr ⟨S, ty⟩)
  · exact .inl ty

/-- A variable that the struct parameters name is a `read` parameter of
the struct type they give it. -/
theorem LocalVars.struct {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) {t : Ty} (inP : P.lookup v.name = some t) :
    v.ty = t ∧ v.access = .readOnly ∧ ∃ S, v.ty = .struct S := by
  rcases h v mem with ⟨-, -, ⟨none, -⟩ | ⟨named, ro, S, ty, -⟩⟩ | ⟨-, -, none, -⟩
  · rw [none] at inP; cases inP
  · rw [named] at inP
    exact ⟨Option.some.inj inP, ro, S, ty⟩
  · rw [none] at inP; cases inP

/-- Every reference among the variables points into a whole variable. -/
theorem LocalVars.varOrigins {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) : Check.RefFacts.VarOrigins vars := by
  refine ⟨fun v mem os ss m tmp access => ?_, fun v mem => ?_⟩
  case refine_2 =>
    rcases h v mem with ⟨-, -, ⟨-, ⟨-, ty | ty⟩ | ⟨-, u, ty, scalar⟩⟩ | ⟨-, -, S, ty, own⟩⟩ | ⟨-, -, -, ty, -⟩
    · rw [ty]; rfl
    · rw [ty]; rfl
    · rw [ty]; rcases scalar with rfl | rfl <;> rfl
    · rw [ty]; exact holdsPointer_struct own
    · rcases ty with ty | ty <;> rw [ty] <;> rfl
  rcases h v mem with ⟨scalar, -⟩ | ⟨-, -, -, -, y, ss', m', alias, shape⟩
  · rcases scalar with h | h | h <;> rw [h] at access <;> cases access
  · rw [alias, Check.Access.alias.injEq] at access
    obtain ⟨rfl, rfl, -⟩ := access
    subst shape
    exact ⟨fun o mem' => ⟨y, List.mem_singleton.mp mem'⟩, by simp [Check.splitPlace_var]⟩

namespace ScalarCheck

/-- Where the checker does not validate ownership, a flow check is skipped. -/
theorem flowCheckAt_loose {s : Check.State} (mode : ScalarMode s) (loose : ¬ Strict s)
    (k : Stage) (check : CheckM Unit) : (flowCheckAt k check).run s = .ok ((), s) := by
  have skip : (s.live && s.phase == .flow && (k == .uses || s.stage == k)) = false := by
    cases live : s.live with
    | false => rfl
    | true =>
      rcases mode.phase with h | h
      · exact absurd ⟨live, h⟩ loose
      · rw [h]; rfl
  change (if (s.live && s.phase == .flow && (k == .uses || s.stage == k)) = true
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

theorem implicitScalar {prog : Program} {s : Check.State} {t : Ty}
    (scalar : t = .int ∨ t = .bool) : (requireImplicitCopy prog t).run s = .ok ((), s) := by
  rw [requireImplicitCopy, StateT.run_bind]
  show (if s.copyChecks = true then _ else pure () : CheckM Unit).run s = _
  cases s.copyChecks with
  | false => rfl
  | true => rcases scalar with h | h <;> subst t <;> rfl

end ScalarCheck

open ScalarCheck

/-- A successful read of a scalar variable gives its type and keeps
the state. Where the checker validates ownership, it is initialized. -/
theorem readPlaceAs {prog : Program} {s s' : Check.State} {x : Name} {v : VarState} {t : Ty}
    (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (ok : (readPlace prog (.var x)).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ (Strict s → initialized v.uninit [] = true) := by
  rw [readPlace_eq, bindOk _ (typeOf_var found)] at ok
  obtain ⟨_, mid, ready, rest⟩ := Check.CallInput.bind_success ok
  cases rest
  have init := requireReadable_init (p := .var x) found
    (fun os ss m tmp eq => by rcases access with h | h | h <;> rw [h] at eq <;> cases eq)
    (fun os eq => by rcases access with h | h | h <;> rw [h] at eq <;> cases eq) ready
  cases valid : initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·) with
  | true =>
    simp only [requireInit, splitPlace, valid, ite_true] at init
    cases init
    exact ⟨rfl, rfl, fun _ => (Bool.and_eq_true_iff.mp valid).1⟩
  | false =>
    simp only [requireInit, splitPlace, valid, Bool.false_eq_true, ite_false] at init
    by_cases strict : Strict s
    · unfold flowThrow flowThrowAt flowCheckAt at init
      obtain ⟨_, _, got, init⟩ := Check.CallInput.bind_success init
      cases got
      simp [strict.1, strict.2] at init
      cases init
    · simp only [flowThrow, flowThrowAt] at init
      rw [flowCheckAt_loose mode strict .uses _] at init
      cases init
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
  cases asRef with
  | true =>
    simp only [Check.checkExprAs_placeRef, indicesOf_var, pure_bind] at check
    exact readPlaceAs mode found access check
  | false =>
    simp only [Check.checkExprAs_place, indicesOf_var, pure_bind] at check
    obtain ⟨u, last, check, reached⟩ := Check.CallInput.bind_success check
    rw [Check.usePlace_false] at check
    unfold copyPlace at check
    cases read : (readPlace prog (.var x)).run s with
    | error e => rw [bindError _ read] at check; contradiction
    | ok pair =>
      obtain ⟨u, mid⟩ := pair
      obtain ⟨rfl, rfl, init⟩ := readPlaceAs mode found access read
      rw [bindOk _ read, bindOk _ (implicitScalar scalar)] at check
      cases check
      rw [Check.reachWhen_copy prog (by rcases scalar with ty | ty <;> rw [ty] <;> rfl)] at reached
      cases reached
      exact ⟨rfl, rfl, init⟩

/-- The checker rejects a variable with no binding in its frame. -/
theorem unknownVariable {prog : Program} {s : Check.State} {x : Name}
    (unknown : s.vars.find? (·.name == x) = none) (asRef : Bool) :
    (checkExprAs prog asRef (.place (.var x))).run s = .error (unknownName x) := by
  have found : (findVar x).run s = .ok (none, s) := by
    change Except.ok (ε := CheckError) (s.vars.find? (·.name == x), s) = _
    rw [unknown]
  have noVar : (Check.lookup x).run s = .error (unknownName x) := by
    unfold Check.lookup
    rw [bindOk _ found]
    rfl
  have noTy : (Check.placeTy prog (.var x)).run s = .error (unknownName x) := by
    rw [Check.placeTy]
    exact bindError _ noVar
  have noRead : (readPlace prog (.var x)).run s = .error (unknownName x) := by
    unfold readPlace
    exact bindError _ noTy
  cases asRef with
  | true => simpa only [Check.checkExprAs_placeRef, indicesOf_var, pure_bind] using noRead
  | false =>
    simp only [Check.checkExprAs_place, indicesOf_var, pure_bind, Check.usePlace_false]
    unfold copyPlace
    exact bindError _ (bindError _ noRead)

end MojoGrimoire.Soundness
