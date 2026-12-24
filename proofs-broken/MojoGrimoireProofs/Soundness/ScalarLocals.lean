import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.ScalarEval
import MojoGrimoireProofs.Soundness.CallFrame
import MojoGrimoireProofs.Soundness.PlainValue

/-!
Scalar local declarations allocate a new cell and assignments write the
existing one, of a variable that may change; no other cell changes, except that a call on the right side
may add cells and overwrite the scalars of variables passed `mut`, and a
list change there, such as `xs.pop()`, may rewrite the cell of its list
local. Initializing a formerly blank slot skips destruction;
overwriting a complete scalar destroys its former value.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- The frame supplies all variable reads required by an expression
derivation, when every function is safe to call with less fuel. -/
theorem ScalarFrame.eval {prog vars env m e t fuel} (frame : ScalarFrame prog m.store vars env)
    (calls : SafeCalls prog fuel) (typed : ScalarTyped prog vars e t) (value : ValueTy t) :
    ScalarEvaluation prog fuel env m e t :=
  evalScalarTyped typed value fuel m calls frame

/-- An assignment of a value that the program writes evaluates it and
stores it. -/
theorem execStmt_assign {prog : Program} {n : Nat} {refs : Bool} {env : Env} {p : Place} {e : Expr} (plain : PlainValue e) :
    execStmt prog (n + 1) refs env (.assign p e) =
      nested 1 (assignTo prog env (placeRef prog n env) (evalOperand prog n env) (loadOperand prog n env)
        (evalExpr prog n env) (evalExpr prog n env · true) (loadGetter prog n env) (storeInto (destroy prog n)) p e >>=
          fun _ => pure env) := by
  rw [execStmt, plain.assign p]
  simp [plain.takes]

/-- Writing a local root after evaluating an initializer that preserves the
frame also preserves the frame with the destination initialized. The
initializer's confined changes can include a different list local. -/
theorem execLocalAssign {prog : Program} {env vars m e fuel} {old new : VarState}
    (frame : ScalarFrame prog m.store vars env) (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty) (access : new.access = old.access)
    (writable : old.access = .owned ∨ old.access = .mutable) (plain : PlainValue e)
    (notStruct : ∀ S, old.ty ≠ .struct S) (newCell : ∀ w, LocalValue old.ty w → ScalarCell new w) (refs : Bool)
    (value : ∀ n < fuel, Executes (evalExpr prog n env e true) m (fun w store =>
      LocalValue old.ty w ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store)) :
    Executes (execStmt prog fuel refs env (.assign (.var old.name) e)) m (fun env' store =>
      env' = env ∧ ScalarFrame prog store (setVar.go new vars) env' ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    have scalarAccess : ScalarAccess old.access := by rcases writable with h | h <;> simp [ScalarAccess, h]
    obtain ⟨loc, -, binding, -, -⟩ := frame.lookupLocal member scalarAccess notStruct
    have lookup : env.lookup new.name = some (varBinding loc new) := by
      simpa [name, varBinding, type, access] using binding
    rw [execStmt_assign plain]
    apply Executes.nested 1
    refine Executes.bind (q := fun _ store => ScalarFrame prog store (setVar.go new vars) env ∧ Confined env env m.store store)
      (assignVariable binding n (value n (Nat.lt_succ_self n)) ?_) fun _ _ held => Executes.pure ⟨rfl, held⟩
    rintro w s ⟨hw, afterEval, confined⟩
    obtain ⟨loc', prior, binding', slot, cell⟩ := afterEval.lookupLocal member scalarAccess notStruct
    rw [binding] at binding'
    cases binding'
    unfold storeInto
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w.narrow).bind
    intro _ state stored
    have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨_, lookup_mem binding, rfl⟩
    have ready : ScalarFrame prog state.store (setVar.go new vars) env ∧ Confined env env m.store state.store :=
      ⟨stored ▸ afterEval.writeVar member name type access
        (by rcases writable with h | h <;> rw [h] <;> nofun) lookup (newCell w.narrow hw.narrow),
        confined.trans (stored ▸ Confined.set w.narrow named fun s fs eq => by
          rw [slot] at eq
          exact cell.notStruct s fs (Option.some.inj eq))⟩
    by_cases empty : prior.empty = true
    · simpa only [empty, ite_true] using Executes.pure ready
    · simp only [empty]
      exact (destroyLocal (cell.nonempty empty) prog n state).executes.weaken fun _ _ ⟨_, same⟩ => same ▸ ready

/-- Updating an existing scalar, a local or a parameter, keeps the bindings
and changes only the target's store cell and the corresponding checker
variable, after the right side, which may call a function. -/
theorem execScalarAssign {prog : Program} {env vars m e fuel} {old new : VarState}
    (frame : ScalarFrame prog m.store vars env) (member : old ∈ vars)
    (name : new.name = old.name) (type : new.ty = old.ty) (access : new.access = old.access)
    (writable : old.access = .owned ∨ old.access = .mutable) (plain : PlainValue e) (single : NoLiteral e)
    (typed : ScalarTyped prog vars e old.ty) (value : ValueTy old.ty)
    (newCell : ∀ w, ScalarValue old.ty w → ScalarCell new w) (refs : Bool)
    (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.assign (.var old.name) e)) m (fun env' store =>
      env' = env ∧ ScalarFrame prog store (setVar.go new vars) env' ∧ Confined env env m.store store) := by
  have notStruct : ∀ S, old.ty ≠ .struct S := fun S h => by
    rcases value with t | t | t <;> rw [t] at h <;> cases h
  obtain ⟨_, _, _, _, cell⟩ :=
    frame.lookupLocal member (by rcases writable with h | h <;> simp [ScalarAccess, h]) notStruct
  have scalar := value.local cell.ty
  apply execLocalAssign frame member name type access writable plain notStruct (fun w typed => newCell w (typed.toScalar scalar)) refs
  intro n enough
  rw [plain.standing single]
  apply (frame.eval (calls.mono (Nat.le_of_lt enough)) typed value).value.weaken
  rintro _ _ ⟨valued, grown⟩
  exact ⟨.scalar (valued.scalar scalar), frame.overwrite grown, Confined.ofOverwrites grown⟩

end MojoGrimoire.Soundness
