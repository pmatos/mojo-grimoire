import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping

/-!
Validating a call with no arguments, in a program of scalar functions,
wherever it appears: as a statement, as an operand or as a value. Every
step of the check reads the state and changes nothing. Success finds the
function that the call runs, which no variable hides, and types the call
at the function's result type. The call gives no reference, so the check
is the same however the call's value is used.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- In a frame of scalars, a successful check that rejects a called
variable finds no variable of the name `f`: neither an `Int` nor a `Bool`
can be called. -/
theorem rejectCalledVar_unbound (prog : Program) {s : Check.State} (f : Name) (typing : CheckM Unit)
    (locals : ∀ v ∈ s.vars, v.ty = .int ∨ v.ty = .bool) :
    CheckReads (rejectCalledVar prog f typing) s (fun _ => s.vars.find? (·.name == f) = none) := by
  unfold rejectCalledVar findVar
  apply CheckReads.bind (P := fun r => r = s.vars.find? (·.name == f))
  · exact CheckReads.bind (CheckReads.get s) fun _ same => same ▸ CheckReads.pure _ rfl
  rintro _ rfl
  cases found : s.vars.find? (·.name == f) with
  | none => exact (CheckReads.rejectMisfit _ _ _).weaken fun _ _ => rfl
  | some v =>
    rcases locals v (List.mem_of_find?_eq_some found) with ty | ty <;>
      simp only [Option.map_some, ty, lacks, hasMethod] <;> exact CheckReads.rejectAfter _ _

/-- Checking a call with no arguments, in a program of scalar functions and
a frame of scalars, reads the state, and types the call at the result type
of the function it runs, however its value is used. -/
theorem checkedCallOperand {prog : Program} {s : Check.State} {f : Name} (mode : ScalarMode s)
    (fragment : ScalarFunctions prog) (locals : ∀ v ∈ s.vars, v.ty = .int ∨ v.ty = .bool)
    (asRef late : Bool) (target : Option Place) (arg : Bool) :
    CheckReads (checkExprAs prog asRef (.call f []) late target arg) s
      (ScalarTypedAs prog (Strict s) s.vars (.call f [])) := by
  unfold checkExprAs
  simp only [requireInPlace]
  apply CheckReads.bind (P := fun _ => True)
  · split
    · rename_i h; simp at h
    · exact CheckReads.pure _ trivial
  intro _ _
  apply CheckReads.bind (rejectCalledVar_unbound prog f _ locals)
  intro _ unbound
  split
  · rename_i sig hsig
    obtain ⟨fd, found, rfl, -⟩ := fragment.signature hsig
    obtain ⟨params, origin⟩ := fragment.callees fd found
    have result : ValueTy fd.result := by
      rcases fragment.result (findCallee_mem fragment.1 found) with h | h | h <;> simp [ValueTy, h]
    simp only [funSig, params, Bool.false_eq_true, ite_false, locationArgs, ownArgs, arityMisfit,
      checkArgs, callOrder, List.length_nil, beq_self_eq_true, ite_true, pure_bind, bind_assoc]
    have copied : copyLast (pure [] : CheckM (List (List Place × Nat))) = pure [] := rfl
    rw [copied]
    apply CheckReads.bind (CheckReads.typedFirst _ (CheckReads.pure (post := (· = [])) s rfl))
    rintro _ rfl
    simp only [checkExclusive, checkExclusive.go, pure_bind, finishCall, recheckArgs, recheckLocs,
      recheckLiterals, finishGetterLoads, gettersHaveCleanup, Bool.false_eq_true, ite_false,
      changedArgs, bind_assoc, Bool.false_and, lateGetter_nil fragment.1, Bool.and_false,
      List.forIn_nil, instCall, refResult, origin, Option.isSome_none]
    apply CheckReads.bind (CheckReads.get _)
    rintro _ rfl
    apply CheckReads.bind (CheckReads.get _)
    rintro _ rfl
    rcases mode.phase with phase | phase <;> simp only [phase] <;>
      exact CheckReads.pure _ (.call (fragment.callee found) unbound result)
  · split
    · simp only [lenCall]; exact CheckReads.rejectAfter _ _
    · simp only [lenCall]; exact CheckReads.rejectAfter _ _
    · exact CheckReads.rejectAfter _ _
    · exact CheckReads.fail _

/-- A call with no arguments in a program of scalar functions reads no
place: no getter is read late through it, and it returns no reference. -/
theorem locOfAs_call {prog : Program} (fragment : ScalarFunctions prog) (f : Name) (st : Bool)
    (mutableOf : Place → CheckM Bool) :
    (do pure (((← locOfAs prog st (.call f []) mutableOf).map (·.1)).getD []) : CheckM (List Place)) =
      pure [] := by
  simp only [locOfAs]
  cases h : callSig prog f with
  | error =>
    funext s
    simp only [findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
    cases (List.find? (fun x => x.name == f) s.vars).isSome <;> rfl
  | ok sig =>
    obtain ⟨_, _, _, _, origin, _⟩ := fragment.signature h
    obtain ⟨self, params, result, o, g⟩ := sig
    cases origin
    funext s
    simp only [findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
    cases (List.find? (fun x => x.name == f) s.vars).isSome <;> rfl

/-- A call with no arguments in a program of scalar functions has no place
for a later operand to change before it is read. -/
theorem lateLocs_call {prog : Program} (fragment : ScalarFunctions prog) (f : Name) :
    lateLocs prog (.call f []) = pure [] := by
  simp only [lateLocs, lateGetter_nil fragment.1, Bool.false_eq_true, ite_false, locsOf, locOf]
  funext s
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get]
  exact congrFun (locOfAs_call fragment f s.strictOrigins passedMutable) s

end MojoGrimoire.Soundness
