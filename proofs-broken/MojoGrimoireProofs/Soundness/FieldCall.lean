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

/-- The block executes at smaller fuel from its parameter frame. It
can only fall through for a function returning nothing. The same
mutable bindings govern a normal exit and an early return. -/
def FieldBlock (prog : Program) (fd : FunDecl) (fuel : Nat) : Prop :=
  ∀ n < fuel, ∀ (m : Machine) (inner : Env),
    ParamCellsAt true prog fd.params m.store inner →
    ScalarFrameAt true prog m.store (funStart prog fd .flow).vars inner →
    ∃ (live : Bool) (after : List VarState), (live = true → fd.result = .noneType) ∧
      Executes (execBlock prog n false inner fd.body) m
        (fun result store => live = true ∧ ScopePostAt true (parameterWrites fd.params inner)
          prog (funStart prog fd .flow).vars after inner m.store result store)
        (ReturnPostAt (parameterWrites fd.params inner) prog fd.result inner m.store)

/-- The parameter frame suffices to run the body and clean up its
locals, preserving the borrowed parts and their types. -/
theorem FieldBlock.run {n : Nat} {inner : Env} (block : FieldBlock prog fd fuel)
    (lt : n < fuel) (origin : fd.origin = none)
    (each : ∀ p ∈ fd.params, FieldParam prog p)
    (distinct : (fd.params.map Param.name).Nodup) (noDeinit : NoDeinit prog) (structs : PlainStructs prog)
    (cells : ParamCellsAt true prog fd.params m.store inner) :
    Executes (runBody prog n fd.origin.isSome inner fd.body) m
      (ReturnPostAt (parameterWrites fd.params inner) prog fd.result inner m.store) := by
  cases n with
  | zero => exact Executes.out _ _
  | succ k =>
    have frame := cells.frameOf (fd := fd) .flow
      (fun p mem => (each p mem).mode.imp_right Or.inr)
      (fun p mem S ty => by
        rcases each p mem with ⟨borrow, -⟩ | ⟨_, scalar⟩
        · exact borrow
        · simp [ty] at scalar)
      distinct noDeinit structs
    obtain ⟨_, _, ends, body⟩ := block k (by omega) m inner cells frame
    simp only [origin, Option.isSome_none]
    exact runScopedBody (k + 1) (fun n eq => by cases eq; exact body) ends

/-- Direct arguments have no temporaries to release. When the result
is discarded its destruction also leaves the caller's store intact. -/
theorem callEnd_fields {base : Array Value} {outer : Env} {writes : List Ref}
    {ps : List Pending} {r : Result} {t : Ty} {discard : Bool} (noDeinit : NoDeinit prog)
    (loads : ∀ p ∈ ps, PendingLoads base p) (none : tempLocs (ps.map (pendingValue base)) = [])
    (typed : Returns t r) (changes : OverwritesAt writes outer base m.store) :
    Executes (callEnd prog fuel env discard ps r (ps.map (pendingValue base))) m
      (fun _ last => OverwritesAt writes outer base last) := by
  have each : ∀ p ∈ ps, NoPendingTemp p := by
    intro p mem o n
    have loaded := loads _ mem
    constructor <;> rintro rfl <;> exact loaded
  have noBack : ∀ a ∈ ps.map (pendingValue base), ∀ b r, a ≠ .tempBack b r := by
    rintro a mem b r rfl
    obtain ⟨before, after, eq⟩ := List.append_of_mem mem
    rw [eq] at none
    clear mem eq
    induction before with
    | nil => cases none
    | cons h _ ih => cases h <;> simp [tempLocs] at none <;> exact ih none
  refine (callEnd_temps noDeinit each (fun i q atArg => ?_) (by simp [none]) noBack
    (fun _ => destroy_returned typed prog fuel m)).weaken fun _ _ ⟨size, kept⟩ =>
      changes.past size _ (by simp [none]) kept
  have mem := temp_mem_tempLocs (as := ps.map (pendingValue base)) (k := i) (q := q)
    (by simp [atArg, pendingValue])
  simp [none] at mem

/-- A validated ordinary call on direct arguments returns its declared
result or discards it. Its effects are restricted to the mutable paths
from the caller's expressions. All caller variables retain their frame. -/
theorem evalCall_fields {s out : Check.State} {callee : Name} {args : List Expr}
    {building asRef late arg : Bool} {target : Option Place} {t : Ty} (discard : Bool)
    (accepted : checkProgram prog = .ok ()) (free : structFree prog callee = true)
    (found : findCallee prog callee = some fd) (origin : fd.origin = none)
    (checked : (checkExprAs prog asRef (.call callee args) late target arg).run s = .ok (t, out))
    (fields : ∀ a ∈ args, ∃ v t, FieldSource prog s.vars a v t)
    (each : ∀ p ∈ fd.params, FieldParam prog p)
    (frame : ScalarFrameAt true prog m.store s.vars env building)
    (body : FieldBlock prog fd fuel) :
    Executes (evalCall prog fuel env (.call callee args) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧ (discard = false → Returns fd.result r) ∧
      ScalarFrameAt true prog store s.vars env building ∧
      let writes := fieldWrites env args fd.params
      OverwritesAt writes (writtenCells env writes) m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    have resolve := callSig_of_found free found
    have noOut : ∀ p ∈ fd.params, p.conv ≠ .out := fun p mem => (each p mem).noOut
    have same := Check.funSig_params_noOut (fd := fd) noOut origin
    have prep := prepareCheckedFields (fuel := j) frame fields (same.symm ▸ each) resolve checked
    rw [same] at prep
    let writes := fieldWrites env args fd.params
    let effect := OverwritesAt writes (writtenCells env writes) m.store
    refine RunsAs.executes (callOrder (Q := fun r s => Returns fd.result r ∧ effect s.store)
      (findStruct_free free) found noOut origin prep ?_ ?_ ?_)
    · rintro ps _ ⟨rfl, loads, -⟩
      exact loads
    · rintro ps after ⟨same, loads, noTemps, bind⟩
      subst after
      apply Executes.runs (post := fun r store => Returns fd.result r ∧ effect store)
      apply callFun_of_body (narrow := fun r s post => ⟨post.1.narrow, post.2⟩)
        (returned := fun r store => Returns fd.result r ∧ effect store)
        j (by rw [List.find?_eq_none]; intro p mem; simp [noOut p mem]) (bind (j - 1))
      · intro n inner machine eq bound
        have distinct := accepted_params_distinct accepted (findCallee_mem free found)
        exact (body.run (n := n) (m := machine) (by omega) origin each distinct frame.noDeinit frame.structs
          bound.cells).weaken fun _ _ h => ⟨h.1, bound.overwrites each h.2.1 h.2.2⟩
      · rintro n r state _ ⟨typed, changes⟩
        exact (callEnd_fields (m := state) frame.noDeinit loads noTemps typed changes).weaken
          fun _ _ kept => ⟨typed, kept⟩
    · rintro r state ⟨⟨v, rfl, hv⟩, grown⟩
      have kept := frame.overwrite grown (.inr accepted)
      cases discard
      · exact ⟨nofun, fun _ => ⟨v, rfl, hv⟩, kept, grown⟩
      · exact ⟨fun _ => rfl, nofun, kept, grown⟩

end MojoGrimoire.Soundness
