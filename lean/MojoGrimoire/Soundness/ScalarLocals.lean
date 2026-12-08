import MojoGrimoire.Soundness.ScalarStore
import MojoGrimoire.Soundness.ScalarEval
import MojoGrimoire.Soundness.CallFrame

/-!
Scalar local declarations allocate a new cell and assignments write the
existing one; no other cell changes, except that a call on the right side
may add cells and overwrite the scalars of variables passed `mut`. Initializing a formerly blank slot skips destruction;
overwriting a complete scalar destroys its former value.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- The state of a scalar local after its declaration. -/
def scalarLocal (x : Name) (t : Ty) (hasValue : Bool) : VarState :=
  ⟨x, t, .owned, if hasValue then [] else [[]], [], if hasValue then [[]] else [], [], []⟩

/-- A complete initializer satisfies the state a declaration records. -/
theorem ScalarCell.initial {x t w} (value : LocalValue t w) : ScalarCell (scalarLocal x t true) w :=
  ⟨.inl rfl, value.ty, .inr value, fun _ => value, by simp [scalarLocal, initialized],
    fun owned => absurd rfl owned⟩

/-- A declaration without an initializer starts blank. -/
theorem ScalarCell.blank {x t} (ty : LocalTy t) :
    ScalarCell (scalarLocal x t false) .uninit :=
  ⟨.inl rfl, ty, .inl rfl, by simp [scalarLocal, initialized], fun _ => rfl,
    fun owned => absurd rfl owned⟩

/-- An uninitialized local has a blank representation. -/
theorem blankLocal {t : Ty} (ty : LocalTy t) (prog : Program) (fuel : Nat)
    (m : Machine) : ReadOnly (blankOf prog fuel t) m .uninit := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => rcases ty with (rfl | rfl) | ⟨u, rfl, -⟩ <;> exact ReadOnly.pure _ _

/-- Allocation extends the frame and leaves the prior environment as its tail. -/
theorem declareSlot {prog : Program} {m : Machine} {env vars x t init w} (frame : ScalarFrame prog m.store vars env)
    (fresh : ∀ u ∈ vars, u.name ≠ x) (cell : ScalarCell (scalarLocal x t init) w) :
    Executes (do pure ((x, ⟨← alloc w, true, t, false⟩) :: env)) m (fun env' store =>
      env' = (x, scalarBinding m.store.size t) :: env ∧
      ScalarFrame prog store (scalarLocal x t init :: vars) env' ∧ Confined env env' m.store store) := by
  apply (allocRoot w m).bind
  rintro _ state ⟨rfl, slot⟩
  exact Executes.pure ⟨rfl, slot ▸ frame.declare fresh cell, slot ▸ Confined.push w rfl⟩

/-- The frame supplies all variable reads required by an expression
derivation, when every function is safe to call with less fuel. -/
theorem ScalarFrame.eval {prog vars env m e t fuel} (frame : ScalarFrame prog m.store vars env)
    (calls : SafeCalls prog fuel) (typed : ScalarTyped prog vars e t) (value : ValueTy t) :
    ScalarEvaluation prog fuel env m e t :=
  evalScalarTyped typed value fuel m calls frame

/-- A declaration of a local may start initialized or blank. An
initializer runs first, gives a value of the local's type, and may
overwrite the store by calling a function; the new cell follows every cell
it leaves. -/
theorem execDecl {prog : Program} {env vars m x t init fuel}
    (frame : ScalarFrame prog m.store vars env) (fresh : ∀ u ∈ vars, u.name ≠ x) (ty : LocalTy t)
    (value : ∀ e, init = some e → ∀ n ≤ fuel, Executes (evalExpr prog n env e) m
      (fun v store => LocalValue t v ∧ Overwrites env m.store store)) (refs : Bool) :
    Executes (execStmt prog fuel refs env (.decl x t init)) m (fun env' store =>
      (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
      ScalarFrame prog store (scalarLocal x t init.isSome :: vars) env' ∧
      Confined env env' m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have grow : ∀ (s : Machine), Overwrites env m.store s.store → ∀ v, ScalarCell (scalarLocal x t init.isSome) v →
        Executes (do pure ((x, ⟨← alloc v, true, t, false⟩) :: env)) s (fun env' store =>
          (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
          ScalarFrame prog store (scalarLocal x t init.isSome :: vars) env' ∧
          Confined env env' m.store store) := fun s grown v cell =>
      (declareSlot (frame.overwrite grown) fresh cell).weaken fun _ _ ⟨eq, next, confined⟩ =>
        ⟨⟨_, eq⟩, next, (Confined.ofOverwrites grown).trans confined⟩
    cases init with
    | none => exact ((blankLocal ty prog n m).bindExec
        (grow m (Overwrites.refl _ _) _ (ScalarCell.blank ty))).nested 1
    | some e =>
      apply Executes.nested 1
      apply (value e rfl n (Nat.le_succ n)).bind
      rintro w s ⟨value, grown⟩
      exact grow s grown w.narrow (ScalarCell.initial value.narrow)

/-- The target of a scalar variable assignment is located after evaluating
its right side, which may call a function; locating it changes nothing. -/
theorem assignVariable {prog : Program} {env m x loc e} {v : VarState} {q : Value → Array Value → Prop}
    {ret} (name : env.lookup x = some (varBinding loc v)) (fuel : Nat)
    (value : Executes (evalExpr prog fuel env e) m q ret) :
    Executes (assignTo prog env (placeRef prog fuel env) (evalOperand prog fuel env)
      (loadOperand prog fuel env) (evalExpr prog fuel env) (.var x) e) m
      (fun p store => q p.1 store ∧ p.2 = ⟨loc, []⟩) ret := by
  simp only [assignTo, splitPlace, name, varBinding, Bool.false_eq_true, ite_false, Interp.intElem,
    fixIndices, locatedDrops_self, pure_bind]
  apply value.bind
  intro w s hw
  exact (readVariableRef name prog fuel s).bindExec (Executes.pure ⟨hw, rfl⟩)

/-- A nonempty scalar slot holds a complete value, including after a
join where it might have been blank on another path. -/
theorem ScalarCell.nonempty {v w} (cell : ScalarCell v w) (present : w.empty ≠ true) :
    LocalValue v.ty w := by
  rcases cell.fits with rfl | hv
  · exact (present rfl).elim
  · exact hv

/-- Updating an existing scalar, a local or a parameter, keeps the bindings
and changes only the target's store cell and the corresponding checker
variable, after the right side, which may call a function. -/
theorem execScalarAssign {prog : Program} {env vars m e fuel} {old new : VarState}
    (frame : ScalarFrame prog m.store vars env) (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty) (access : new.access = old.access)
    (typed : ScalarTyped prog vars e old.ty) (value : ValueTy old.ty)
    (newCell : ∀ w, ScalarValue old.ty w → ScalarCell new w) (refs : Bool)
    (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.assign (.var old.name) e)) m (fun env' store =>
      env' = env ∧ ScalarFrame prog store (setVar.go new vars) env' ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have notStruct : ∀ S, old.ty ≠ .struct S := fun S h => by
      rcases value with t | t | t <;> rw [t] at h <;> cases h
    obtain ⟨loc, -, binding, -, -⟩ := frame.lookupLocal member notStruct
    have lookup : env.lookup new.name = some (varBinding loc new) := by
      simpa [name, varBinding, type, access] using binding
    apply Executes.nested 1
    apply (assignVariable binding n (frame.eval (calls.mono (Nat.le_succ n)) typed value).value).bind
    rintro ⟨w, r⟩ s ⟨⟨hw, grown⟩, rfl⟩
    obtain ⟨loc', prior, binding', slot, cell⟩ := (frame.overwrite grown).lookupLocal member notStruct
    rw [binding] at binding'
    cases binding'
    have hw := hw.scalar (value.local cell.ty)
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w.narrow).bind
    intro _ state stored
    have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨_, lookup_mem binding, rfl⟩
    have ready : Executes (pure env) state (fun env' store =>
        env' = env ∧ ScalarFrame prog store (setVar.go new vars) env' ∧ Confined env env m.store store) :=
      Executes.pure ⟨rfl, stored ▸ (frame.overwrite grown).write lookup (newCell w.narrow hw.narrow),
        (Confined.ofOverwrites grown).trans (stored ▸ Confined.set w.narrow named)⟩
    by_cases empty : prior.empty = true
    · simpa only [empty, ite_true] using ready
    · simp only [empty]
      exact (destroyLocal (cell.nonempty empty) prog n state).bindExec ready

end MojoGrimoire.Soundness
