import MojoGrimoireProofs.Soundness.FieldCall
import MojoGrimoireProofs.Soundness.ScalarCall
import MojoGrimoireProofs.Check.KeepFragments

/-!
A mutable parameter grants permission for its entire borrow, including
all the fields it can pass on. Nested calls return effects at the
argument paths. The block needs effects at its own parameter paths.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {fd : FunDecl} {m : Machine} {env : Env}
  {vars : List VarState} {allowed : List Ref}

/-- The parameter list and the actual bindings determine all permissions
at body entry, even though the variable records are in reverse order. -/
theorem ParamCellsAt.permissions {store}
    (cells : ParamCellsAt true prog fd.params store env)
    (frame : ScalarFrameAt true prog store (funStart prog fd .flow).vars env)
    (each : ∀ p ∈ fd.params, FieldParam prog p) :
    FieldPermissions (funStart prog fd .flow).vars env (parameterWrites fd.params env) := by
  intro v mem writable b lookup
  change v ∈ bodyStates fd at mem
  rw [bodyStates_of_no_out fd (fun p hp => (each p hp).noOut)] at mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  have hp := List.mem_reverse.mp hp
  obtain ⟨c, paired⟩ := exists_zip_of_mem_left cells.length.symm hp
  have name := (cells.cells _ _ paired).1
  rw [paramState_name, ← name, lookup_of_mem frame.envDistinct (List.of_mem_zip paired).2] at lookup
  cases Option.some.inj lookup
  rcases (each p hp).mode with read | change
  · rw [paramState_read read] at writable
    cases writable
  · exact List.mem_filterMap.mpr ⟨_, paired, by simp [change]⟩

/-- After a nested call statement the caller has the same variables.
Each field the call changed is covered by a mutable binding of this
body. The only hypothesis about the callee's execution concerns its
block at smaller fuel. -/
theorem checkedFieldCall {s out : Check.State} {callee : Name} {args : List Expr}
    {caller : FunDecl} {fuel : Nat}
    (accepted : checkProgram prog = .ok ()) (free : structFree prog callee = true)
    (found : findCallee prog callee = some fd) (origin : fd.origin = none)
    (fields : ∀ a ∈ args, ∃ v t, FieldSource prog s.vars a v t)
    (each : ∀ p ∈ fd.params, FieldParam prog p)
    (checked : (checkStmt prog caller (.expr (.call callee args))).run s = .ok ((), out))
    (frame : ScalarFrameAt true prog m.store s.vars env) (permit : FieldPermissions s.vars env allowed)
    (body : FieldBlock prog fd fuel) :
    out.vars = s.vars ∧ out.live = s.live ∧
    Executes (execStmt prog fuel false env (.expr (.call callee args))) m
      (ScopePostAt true allowed prog s.vars out.vars env m.store) := by
  have plain : Untouched.plainArgs args = true := by
    apply (Untouched.plainArgs_iff args).mpr
    intro a mem
    obtain ⟨_, _, source⟩ := fields _ mem
    exact source.plain
  obtain ⟨same, live, _, _, _, run⟩ := checkStmt_directCall plain checked
  have params := funSig_params_noOut (fd := fd) (fun p mem => (each p mem).noOut) origin
  have argsOk := checkedFieldArgs fields (params.symm ▸ each) (callSig_of_found free found) run
  rw [params] at argsOk
  have covered := permit.covers frame argsOk.2.1
  refine ⟨same, live, ?_⟩
  have discard : ∀ k < fuel, Executes (evalCall prog k env (.call callee args) [] [] [] true) m
      (fun r store => r = .value .none ∧ ScopePostAt true allowed prog s.vars s.vars env m.store env store) := by
    intro k lt
    have smaller : FieldBlock prog fd k := fun n hn => body n (Nat.lt_trans hn lt)
    refine (evalCall_fields true accepted free found origin run fields each frame smaller).weaken ?_
    rintro _ _ ⟨none, -, restored, effect⟩
    have writes : OverwritesAt allowed env m.store _ := (effect.within covered).mono (fun _ mem => (List.mem_filter.mp (mem_of_named mem)).1)
    exact ⟨none rfl, ScopePost.same restored rfl (Confined.ofOverwrites writes)⟩
  rw [same]
  refine (execDiscardedCall discard).weaken ?_
  rintro _ _ ⟨rfl, done⟩
  exact done

end MojoGrimoire.Soundness
