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

end ScalarCheck

open ScalarCheck

end MojoGrimoire.Soundness
