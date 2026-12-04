import MojoGrimoire.Soundness.ScalarCall
import MojoGrimoire.Soundness.ScalarElab
import MojoGrimoire.Soundness.ScalarSimple

/-!
Validating a statement that calls a function with no arguments, in a
program of scalar functions. Every step of the check reads the state and
changes nothing, and success finds the function that the call runs. The
call gives no reference, so the statement locates nothing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A program with no structs declares no struct of any name. -/
theorem findStruct_nil {prog : Program} (noStructs : prog.structs = []) (s : Name) :
    findStruct prog s = .none := by
  simp [findStruct, noStructs]

/-- With no structs, the callee of a call is one of the program's functions. -/
theorem findCallee_mem {prog : Program} (noStructs : prog.structs = []) {f : Name} {fd : FunDecl}
    (found : findCallee prog f = some fd) : fd ∈ prog.funs := by
  unfold findCallee at found
  cases hf : findFun prog f with
  | some g =>
    rw [hf] at found
    cases found
    exact List.mem_of_find?_eq_some hf
  | none =>
    rw [hf] at found
    split at found
    · simp_all
    · simp [findStruct_nil noStructs] at found
    · simp at found

/-- With no structs, a call's signature is that of the function it runs. -/
theorem callSig_ok {prog : Program} (noStructs : prog.structs = []) {f : Name} {sig : Signature}
    (ok : callSig prog f = .ok sig) : ∃ fd, findCallee prog f = some fd ∧ sig = funSig fd false := by
  unfold callSig at ok
  cases hc : findCallee prog f with
  | some fd =>
    simp only [findStruct_nil noStructs, hc] at ok
    cases ok
    exact ⟨fd, rfl, rfl⟩
  | none =>
    simp only [findStruct_nil noStructs, hc] at ok
    split at ok <;> exact nomatch ok

/-- Checking a call with no arguments, to a function with no parameters and
no origin, reads the state, and finds the function. -/
theorem checkCallExpr {prog : Program} {s : Check.State} {f : Name} (phase : s.phase = .flow)
    (noStructs : prog.structs = [])
    (callees : ∀ fd, findCallee prog f = some fd → fd.params = [] ∧ fd.origin = none) :
    CheckReads (checkExprAs prog false (.call f [])) s
      (fun _ => ∃ fd, findCallee prog f = some fd) := by
  unfold checkExprAs
  simp only [requireInPlace]
  apply CheckReads.bind (P := fun _ => True)
  · split
    · rename_i h; simp at h
    · exact CheckReads.pure _ trivial
  intro _ _
  apply CheckReads.bind (ScalarStmtCheck.rejectCalledVar_reads prog s f _)
  intro _ _
  split
  · rename_i sig hsig
    obtain ⟨fd, found, rfl⟩ := callSig_ok noStructs hsig
    obtain ⟨params, origin⟩ := callees fd found
    simp only [funSig, params, Bool.false_eq_true, ite_false, locationArgs, ownArgs, arityMisfit,
      checkArgs, callOrder, List.length_nil, beq_self_eq_true, ite_true, pure_bind, bind_assoc]
    have copied : copyLast (pure [] : CheckM (List (List Place × Nat))) = pure [] := rfl
    rw [copied]
    apply CheckReads.bind (CheckReads.typedFirst _ (CheckReads.pure (post := (· = [])) s rfl))
    rintro _ rfl
    simp only [checkExclusive, checkExclusive.go, pure_bind, finishCall, recheckArgs, recheckLocs,
      recheckLiterals, finishGetterLoads, gettersHaveCleanup, Bool.false_eq_true, ite_false,
      changedArgs, bind_assoc, Bool.false_and]
    have empty : ∀ (g : List Place × Nat → CheckM Unit), ([] : List (List Place × Nat)).forM g = pure () :=
      fun _ => rfl
    have loop : ∀ (g : Place → PUnit → CheckM (ForInStep PUnit)),
        forIn ([] : List Place) PUnit.unit g = pure PUnit.unit := fun _ => rfl
    simp only [empty, loop, pure_bind, instCall, refResult, origin, Option.isSome_none,
      Bool.false_and, Bool.false_eq_true, ite_false, bind_assoc]
    apply CheckReads.bind (CheckReads.get s)
    intro st same
    rw [same]
    simp only [phase]
    exact CheckReads.pure s ⟨fd, found⟩
  · split
    · simp only [lenCall]; exact CheckReads.rejectAfter _ _
    · simp only [lenCall]; exact CheckReads.rejectAfter _ _
    · exact CheckReads.rejectAfter _ _
    · exact CheckReads.fail _

/-- A call to a function with no origin points into no temporary. -/
theorem tempOrigin_call {prog : Program} {s : Check.State} {f : Name}
    (noStructs : prog.structs = [])
    (callees : ∀ fd, findCallee prog f = some fd → fd.params = [] ∧ fd.origin = none) :
    CheckReads (tempOrigin prog false (.call f [])) s (· = false) := by
  rw [tempOrigin]
  simp only [findVar, bind_assoc]
  apply CheckReads.bind (CheckReads.get s)
  intro st same
  rw [same]
  split
  · rename_i hsig
    obtain ⟨fd, found, eq⟩ := callSig_ok noStructs hsig
    have origin := (callees fd found).2
    simp [funSig, origin] at eq
  · simp only [pure_bind]
    split <;> exact CheckReads.pure s rfl

/-- Checking a call statement reads the state, and finds the function. -/
theorem checkedScalarCall {prog : Program} {sig : FunDecl} {s : Check.State} {f : Name}
    (phase : s.phase = .flow) (noStructs : prog.structs = [])
    (callees : ∀ fd, findCallee prog f = some fd → fd.params = [] ∧ fd.origin = none) :
    CheckReads (checkSimple prog sig (.expr (.call f []))) s
      (fun _ => ∃ fd, findCallee prog f = some fd) := by
  unfold checkSimple
  have setter : checkSetter prog (.call f []) = pure () := rfl
  simp only [setter, pure_bind, checkExpr]
  apply CheckReads.bind (checkCallExpr phase noStructs callees)
  intro _ found
  apply CheckReads.bind (tempOrigin_call (s := s) noStructs callees)
  rintro _ rfl
  exact CheckReads.pure s found

/-- In a program of scalar functions, the function that a call runs takes
no parameters and returns no reference. -/
theorem ScalarFunctions.callees {prog : Program} (fragment : ScalarFunctions prog) {f : Name} :
    ∀ fd, findCallee prog f = some fd → fd.params = [] ∧ fd.origin = none := by
  intro fd found
  have h := fragment.2 fd (findCallee_mem fragment.1 found)
  simp only [scalarFun, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.2⟩

/-- A checked call statement keeps the frame and every variable's state. -/
theorem checkedCallStmt {prog sig s s' f} (phase : s.phase = .flow) (locals : ScalarVars s.vars)
    (fragment : ScalarFunctions prog)
    (check : (checkSimple prog sig (.expr (.call f []))).run s = .ok ((),s')) :
    CheckedScalarStmt prog (.expr (.call f [])) s s' := by
  obtain ⟨same, fd, found⟩ := checkedScalarCall phase fragment.1 fragment.callees () s' check
  subst s'
  have mem := findCallee_mem fragment.1 found
  exact .ofScope locals (RunsStmt.call (findStruct_nil fragment.1 f) found
    (fragment.callees fd found).1 mem) (ScalarChanges.unchanged _) rfl rfl

end MojoGrimoire.Soundness
