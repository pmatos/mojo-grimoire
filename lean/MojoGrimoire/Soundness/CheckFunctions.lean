import MojoGrimoire.Check.ElaborationSignatureValidity
import MojoGrimoire.Soundness.CheckMain

/-!
Acceptance of a program with any number of functions checks the body of
each of them in the flow phase, whatever the recorded declaration order.
The body of a function is checked from the frame of its parameters, and
an accepted program has a `main` for the run to call.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The state just before the type or flow phase checks the body of `fd`:
its parameters, bound by their conventions, are its only locals. -/
def funStart (fd : FunDecl) (phase : Phase) : Check.State :=
  { vars := fd.params.reverse.map paramState, live := true, stale := [], changes := [], phase,
    stage := .ends, strictIndices := false, folds := false }

/-- A parameterless function starts from the same empty frame as main. -/
theorem funStart_params_nil {fd : FunDecl} (params : fd.params = []) (phase : Phase) :
    funStart fd phase = mainStart phase := by
  simp [funStart, mainStart, params]

/-- A successful check of a function checked its whole body from the frame
of its parameters. -/
theorem checkFun_block {prog : Program} {fd : FunDecl} {phase : Phase} {r : BodyResult}
    (hc : checkFun prog false phase .ends fd = .ok r) :
    ∃ st, (checkBlock prog fd fd.body).run (funStart fd phase) = .ok ((), st) := by
  cases hb : (checkBlock prog fd fd.body).run (funStart fd phase) with
  | ok pair => exact ⟨pair.2, rfl⟩
  | error err =>
    exfalso
    simp only [funStart, StateT.run] at hb
    unfold checkFun checkBody at hc
    cases h1 : checkConventions fd.name fd.params with
    | error e => simp [h1, bind, Except.bind] at hc
    | ok u =>
      cases h2 : checkSignature prog fd with
      | error e => simp [h1, h2, bind, Except.bind] at hc
      | ok v =>
        simp only [h1, h2, bind, Except.bind] at hc
        split at hc
        · cases hc
        · simp only [List.map_reverse] at hb hc
          simp only [StateT.run, StateT.bind, bind, Except.bind] at hc
          rw [hb] at hc
          cases hc

/-- Each function of an accepted program passes its full flow check. -/
theorem accepted_fun_flow {prog : Program} (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) :
    ∃ r, checkFun prog false .flow .ends fd = .ok r := by
  obtain ⟨missing, _, hf⟩ := accepted_phases accepted
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  have scheduled := TempPrefixPreservation.schedule_fun prog i fd found
  have body : (fd.name, fun st => checkFun prog false .flow st fd) ∈ declBodies prog false .flow := by
    simp only [declBodies, List.mem_flatMap]
    exact ⟨.func i, scheduled, by simp [found]⟩
  exact ((ValidationPreservation.flow_iff prog false missing).mp hf).2.1 _ body

/-- An accepted program declares the `main` that a run looks up. -/
theorem accepted_main {prog : Program} (accepted : checkProgram prog = .ok ()) :
    ∃ fd, findFun prog "main" = some fd ∧ fd ∈ prog.funs := by
  obtain ⟨missing, _, hf⟩ := accepted_phases accepted
  have main := ((ValidationPreservation.flow_iff prog false missing).mp hf).2.2
  obtain ⟨fd, found⟩ := Option.isSome_iff_exists.mp main
  exact ⟨fd, found, List.mem_of_find?_eq_some found⟩

/-- The flow check of every function of an accepted program covers its
whole body, from the frame of its parameters. -/
theorem accepted_fun_block {prog : Program} (accepted : checkProgram prog = .ok ())
    {fd : FunDecl} (mem : fd ∈ prog.funs) :
    ∃ st, (checkBlock prog fd fd.body).run (funStart fd .flow) = .ok ((), st) := by
  obtain ⟨r, hc⟩ := accepted_fun_flow accepted mem
  exact checkFun_block hc

end MojoGrimoire.Soundness
