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
