import MojoGrimoireProofs.Soundness.FieldReturn
import MojoGrimoireProofs.Soundness.ScopedBody
import MojoGrimoireProofs.Soundness.ScalarParamState
import MojoGrimoireProofs.Soundness.ScalarCallValue

/-!
Direct field arguments through the whole call, from validation to
function-exit cleanup and delivery of the result. The induction
hypothesis needed by step 3a of #34 is on the block at smaller fuel,
with permissions computed from the actual parameter bindings.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {fd : FunDecl} {m : Machine} {env : Env} {fuel : Nat}

/-- The block executes at smaller fuel from its parameter frame, behind the
mark of the body. It
can only fall through for a function returning nothing. The same
mutable bindings govern a normal exit and an early return. -/
def FieldBlock (prog : Program) (fd : FunDecl) (fuel : Nat) : Prop :=
  ∀ n < fuel, ∀ (m : Machine) (inner : Env),
    ParamCellsAt true prog fd.params m.store inner →
    ScalarFrameAt true prog m.store (funStart prog fd .flow).vars (frameMark :: inner) →
    ∃ (live : Bool) (after : List VarState), (live = true → fd.result = .noneType) ∧
      Executes (execBlock prog n false (frameMark :: inner) fd.body) m
        (fun result store => live = true ∧ ScopePostAt true (parameterWrites fd.params inner)
          prog (funStart prog fd .flow).vars after (frameMark :: inner) m.store result store)
        (ReturnPostAt (parameterWrites fd.params inner) prog fd.result (frameMark :: inner) m.store)

/-- The parameter frame suffices to run the body and clean up its
locals, preserving the borrowed parts and their types. -/
theorem FieldBlock.run {n : Nat} {inner : Env} (block : FieldBlock prog fd fuel)
    (lt : n < fuel) (origin : fd.origin = none)
    (each : ∀ p ∈ fd.params, FieldParam prog p) (unmarked : ∀ p ∈ fd.params, p.name ≠ frameMark.1)
    (distinct : (fd.params.map Param.name).Nodup) (noDeinit : NoDeinit prog) (structs : PlainStructs prog)
    (cells : ParamCellsAt true prog fd.params m.store inner) :
    Executes (runBody prog n fd.origin.isSome inner fd.body) m
      (ReturnPostAt (parameterWrites fd.params inner) prog fd.result inner m.store) := by
  cases n with
  | zero => exact Executes.out _ _
  | succ k =>
    have frame := (cells.frameOf (fd := fd) .flow
      (fun p mem => (each p mem).mode.imp_right Or.inr)
      (fun p mem S ty => by
        rcases each p mem with ⟨borrow, -⟩ | ⟨_, scalar⟩
        · exact borrow
        · simp [ty] at scalar)
      distinct noDeinit structs).mark (funStart_unmarked .flow unmarked)
    obtain ⟨_, _, ends, body⟩ := block k (by omega) m inner cells frame
    simp only [origin, Option.isSome_none]
    exact runScopedBody (k + 1) (fun n eq => by cases eq; exact body) ends

end MojoGrimoire.Soundness
