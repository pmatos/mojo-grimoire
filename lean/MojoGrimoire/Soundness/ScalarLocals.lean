import MojoGrimoire.Soundness.ScalarStore
import MojoGrimoire.Soundness.ScalarEval
import MojoGrimoire.Soundness.CallFrame

/-!
Scalar local declarations allocate a new cell and assignments write the
existing one; no other cell changes. Initializing a formerly blank slot skips destruction;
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

/-- The frame supplies all variable reads required by an expression derivation. -/
theorem ScalarFrame.eval {vars env m e t} (frame : ScalarFrame m.store vars env)
    (prog : Program) (typed : ScalarTyped vars e t) : ScalarEvaluation prog env m e t := by
  let s : Check.State := {vars, live := true, stale := [], changes := []}
  exact evalScalarTyped (s := s) (frame.agrees prog) (fun _ => rfl) typed

/-- A scalar declaration may start initialized or blank. -/
theorem execScalarDecl {prog : Program} {env vars m x t init}
    (frame : ScalarFrame m.store vars env) (fresh : ∀ u ∈ vars, u.name ≠ x)
    (scalar : t = .int ∨ t = .bool)
    (typed : ∀ e, init = some e → ScalarTyped vars e t) (refs : Bool) (fuel : Nat) :
    Executes (execStmt prog fuel refs env (.decl x t init)) m (fun env' store =>
      env' = (x, scalarBinding m.store.size t) :: env ∧
      ScalarFrame store (scalarLocal x t init.isSome :: vars) env' ∧
      Confined env env' m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    cases init with
    | none => exact ((blankScalar scalar prog n m).bindExec
        (declareSlot frame fresh (ScalarCell.blank scalar))).nested 1
    | some e =>
      have read := (frame.eval prog (typed e rfl)).value n
      obtain ⟨w, value, run⟩ := read
      exact (run.bindExec (declareSlot frame fresh (ScalarCell.initial value))).nested 1

/-- The target of a scalar variable assignment is located after evaluating
its right side. Neither step changes the machine. -/
theorem assignVariable {prog : Program} {env m x loc t e w}
    (name : env.lookup x = some (scalarBinding loc t)) (fuel : Nat)
    (value : ReadOnly (evalExpr prog fuel env e) m w) :
    ReadOnly (assignTo prog env (placeRef prog fuel env) (evalOperand prog fuel env)
      (loadOperand prog fuel env) (evalExpr prog fuel env) (.var x) e) m (w, ⟨loc, []⟩) := by
  simp only [assignTo, splitPlace, name, scalarBinding, Bool.false_eq_true, ite_false, intElem,
    fixIndices, pure_bind]
  exact value.bind ((readVariableRef name prog fuel m).bind (ReadOnly.pure _ _))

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
  induction env with
  | nil => simp at found
  | cons head rest ih =>
    obtain ⟨y, c⟩ := head
    by_cases same : x = y
    · subst same
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at found
      subst found
      exact .head _
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr same] at found
      exact .tail _ (ih found)

/-- Updating an existing owned scalar keeps the bindings and changes only
the target's store cell and the corresponding checker variable. -/
theorem execScalarAssign {prog : Program} {env vars m e} {old new : VarState}
    (frame : ScalarFrame m.store vars env) (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty) (typed : ScalarTyped vars e old.ty)
    (newCell : ∀ w, ScalarValue old.ty w → ScalarCell new w) (refs : Bool) (fuel : Nat) :
    Executes (execStmt prog fuel refs env (.assign (.var old.name) e)) m (fun env' store =>
      env' = env ∧ ScalarFrame store (setVar.go new vars) env' ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    obtain ⟨loc, prior, binding, slot, cell⟩ := frame.lookup member
    have lookup : env.lookup new.name = some (scalarBinding loc new.ty) := by simpa [name, type] using binding
    obtain ⟨w, hw, value⟩ := (frame.eval prog typed).value n
    apply Executes.nested 1
    apply (assignVariable binding n value).bindExec
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w).bind
    intro _ state stored
    have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨_, lookup_mem binding, rfl⟩
    have ready : Executes (pure env) state (fun env' store =>
        env' = env ∧ ScalarFrame store (setVar.go new vars) env' ∧ Confined env env m.store store) :=
      Executes.pure ⟨rfl, stored ▸ frame.write lookup (newCell w hw), stored ▸ Confined.set w named⟩
    by_cases empty : prior.empty = true
    · simpa only [empty, ite_true] using ready
    · simp only [empty]
      exact (destroyScalar (cell.nonempty empty) prog n state).bindExec ready

end MojoGrimoire.Soundness
