import MojoGrimoire.Soundness.ScalarStore
import MojoGrimoire.Soundness.ScalarEval
import MojoGrimoire.Soundness.CallFrame

/-!
Scalar local declarations allocate a new cell and assignments write the
existing one; no other cell changes, except that a call on the right side
may extend the store. Initializing a formerly blank slot skips destruction;
overwriting a complete scalar destroys its former value.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The state of a scalar local after its declaration. -/
def scalarLocal (x : Name) (t : Ty) (hasValue : Bool) : VarState :=
  ⟨x, t, .owned, if hasValue then [] else [[]], [], if hasValue then [[]] else [], [], []⟩

/-- A complete initializer satisfies the state a declaration records. -/
theorem ScalarCell.initial {x t w} (value : ScalarValue t w) : ScalarCell (scalarLocal x t true) w := by
  have scalar : t = .int ∨ t = .bool := by cases value <;> simp
  exact ⟨rfl, scalar, .inr value, fun _ => value, by simp [scalarLocal, initialized]⟩

/-- A declaration without an initializer starts blank. -/
theorem ScalarCell.blank {x t} (scalar : t = .int ∨ t = .bool) :
    ScalarCell (scalarLocal x t false) .uninit :=
  ⟨rfl, scalar, .inl rfl, by simp [scalarLocal, initialized], fun _ => rfl⟩

/-- The interpreter allocates a new cell exactly after the previous store. -/
theorem allocRoot (w : Value) (m : Machine) :
    Executes (alloc w) m (fun r store => r = ⟨m.store.size, []⟩ ∧ store = m.store.push w) :=
  fun _ => ⟨rfl, rfl, rfl⟩

/-- Uninitialized scalars have a blank representation. -/
theorem blankScalar {t : Ty} (scalar : t = .int ∨ t = .bool) (prog : Program) (fuel : Nat)
    (m : Machine) : ReadOnly (blankOf prog fuel t) m .uninit := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => rcases scalar with rfl | rfl <;> exact ReadOnly.pure _ _

/-- Allocation extends the frame and leaves the prior environment as its tail. -/
theorem declareSlot {m : Machine} {env vars x t init w} (frame : ScalarFrame m.store vars env)
    (fresh : ∀ u ∈ vars, u.name ≠ x) (cell : ScalarCell (scalarLocal x t init) w) :
    Executes (do pure ((x, ⟨← alloc w, true, t, false⟩) :: env)) m (fun env' store =>
      env' = (x, scalarBinding m.store.size t) :: env ∧
      ScalarFrame store (scalarLocal x t init :: vars) env' ∧ Confined env env' m.store store) := by
  apply (allocRoot w m).bind
  rintro _ state ⟨rfl, slot⟩
  exact Executes.pure ⟨rfl, slot ▸ frame.declare fresh cell, slot ▸ Confined.push w rfl⟩

/-- The frame supplies all variable reads required by an expression
derivation, when every function is safe to call with less fuel. -/
theorem ScalarFrame.eval {prog vars env m e t fuel} (frame : ScalarFrame m.store vars env)
    (calls : SafeCalls prog fuel) (typed : ScalarTyped prog vars e t) :
    ScalarEvaluation prog fuel env m e t :=
  evalScalarTyped typed fuel m calls frame

/-- A scalar declaration may start initialized or blank. An initializer
runs first, and may extend the store by calling a function; the new cell
follows every cell it leaves. -/
theorem execScalarDecl {prog : Program} {env vars m x t init fuel}
    (frame : ScalarFrame m.store vars env) (fresh : ∀ u ∈ vars, u.name ≠ x)
    (scalar : t = .int ∨ t = .bool)
    (typed : ∀ e, init = some e → ScalarTyped prog vars e t) (refs : Bool)
    (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.decl x t init)) m (fun env' store =>
      (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
      ScalarFrame store (scalarLocal x t init.isSome :: vars) env' ∧
      Confined env env' m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have grow : ∀ (s : Machine), Extends m.store s.store → ∀ v, ScalarCell (scalarLocal x t init.isSome) v →
        Executes (do pure ((x, ⟨← alloc v, true, t, false⟩) :: env)) s (fun env' store =>
          (∃ loc, env' = (x, scalarBinding loc t) :: env) ∧
          ScalarFrame store (scalarLocal x t init.isSome :: vars) env' ∧
          Confined env env' m.store store) := fun s grown v cell =>
      (declareSlot (frame.extend grown) fresh cell).weaken fun _ _ ⟨eq, next, confined⟩ =>
        ⟨⟨_, eq⟩, next, (Confined.ofExtends grown).trans confined⟩
    cases init with
    | none => exact ((blankScalar scalar prog n m).bindExec
        (grow m (Extends.refl _) _ (ScalarCell.blank scalar))).nested 1
    | some e =>
      apply Executes.nested 1
      apply ((frame.eval (calls.mono (Nat.le_succ n)) (typed e rfl)).value).bind
      rintro w s ⟨value, grown⟩
      exact grow s grown w (ScalarCell.initial (value.scalar scalar))

/-- The target of a scalar variable assignment is located after evaluating
its right side, which may call a function; locating it changes nothing. -/
theorem assignVariable {prog : Program} {env m x loc t e} {q : Value → Array Value → Prop} {ret}
    (name : env.lookup x = some (scalarBinding loc t)) (fuel : Nat)
    (value : Executes (evalExpr prog fuel env e) m q ret) :
    Executes (assignTo prog env (placeRef prog fuel env) (evalOperand prog fuel env)
      (loadOperand prog fuel env) (evalExpr prog fuel env) (.var x) e) m
      (fun p store => q p.1 store ∧ p.2 = ⟨loc, []⟩) ret := by
  simp only [assignTo, splitPlace, name, scalarBinding, Bool.false_eq_true, ite_false, intElem,
    fixIndices, pure_bind]
  apply value.bind
  intro w s hw
  exact (readVariableRef name prog fuel s).bindExec (Executes.pure ⟨hw, rfl⟩)

/-- A nonempty scalar slot holds a complete value, including after a
join where it might have been blank on another path. -/
theorem ScalarCell.nonempty {v w} (cell : ScalarCell v w) (present : w.empty ≠ true) :
    ScalarValue v.ty w := by
  rcases cell.fits with rfl | hv
  · exact (present rfl).elim
  · exact hv

/-- A variable that the environment finds is one of its bindings. -/
theorem lookup_mem {env : Env} {x : Name} {b : Binding} (found : env.lookup x = some b) :
    (x, b) ∈ env := by
  obtain ⟨pre, post, eq, _⟩ := List.lookup_eq_some_iff.mp found
  simp [eq]

/-- Updating an existing owned scalar keeps the bindings and changes only
the target's store cell and the corresponding checker variable, after
the right side, which may extend the store by calling a function. -/
theorem execScalarAssign {prog : Program} {env vars m e fuel} {old new : VarState}
    (frame : ScalarFrame m.store vars env) (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty) (typed : ScalarTyped prog vars e old.ty)
    (newCell : ∀ w, ScalarValue old.ty w → ScalarCell new w) (refs : Bool)
    (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.assign (.var old.name) e)) m (fun env' store =>
      env' = env ∧ ScalarFrame store (setVar.go new vars) env' ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    obtain ⟨loc, -, binding, -, -⟩ := frame.lookup member
    have lookup : env.lookup new.name = some (scalarBinding loc new.ty) := by simpa [name, type] using binding
    apply Executes.nested 1
    apply (assignVariable binding n (frame.eval (calls.mono (Nat.le_succ n)) typed).value).bind
    rintro ⟨w, r⟩ s ⟨⟨hw, grown⟩, rfl⟩
    obtain ⟨loc', prior, binding', slot, cell⟩ := (frame.extend grown).lookup member
    rw [binding] at binding'
    cases binding'
    have hw := hw.scalar cell.scalar
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w).bind
    intro _ state stored
    have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨_, lookup_mem binding, rfl⟩
    have ready : Executes (pure env) state (fun env' store =>
        env' = env ∧ ScalarFrame store (setVar.go new vars) env' ∧ Confined env env m.store store) :=
      Executes.pure ⟨rfl, stored ▸ (frame.extend grown).write lookup (newCell w hw),
        (Confined.ofExtends grown).trans (stored ▸ Confined.set w named)⟩
    by_cases empty : prior.empty = true
    · simpa only [empty, ite_true] using ready
    · simp only [empty]
      exact (destroyScalar (cell.nonempty empty) prog n state).bindExec ready

end MojoGrimoire.Soundness
