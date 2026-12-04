import MojoGrimoire.Soundness.Statement

/-!
The program-level checker exposes its type and flow checks of main to
the soundness proof. In a single-function program both phases must have
visited the same body that the interpreter executes. The scalar proof uses
only the flow-phase result; the type-phase result is kept for later
fragments.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Acceptance supplies successful results from both the ordinary type and flow phases. -/
theorem accepted_phases {prog : Program} (h : checkProgram prog = .ok ()) :
    ∃ missing, checkTypes prog false = .ok missing ∧ checkFlow prog false missing = .ok () := by
  cases ht : checkTypes prog false with
  | error err => simp [checkProgram, checkWithBodies, checkTiers, ht, bind, Except.bind] at h
  | ok missing =>
    refine ⟨missing, rfl, ?_⟩
    cases hf : checkFlow prog false missing with
    | error err => simp [checkProgram, checkWithBodies, checkTiers, ht, hf, bind, Except.bind] at h
    | ok => rfl

/-- The state just before the type or flow phase checks a parameterless main body. -/
def mainStart (phase : Phase) : Check.State :=
  { vars := [], live := true, stale := [], changes := [], phase, stage := .ends,
    strictIndices := false, folds := false }

/-- The complete signature of a scalar entry point. -/
def mainDecl (body : List Stmt) : FunDecl := ⟨"main", [], .noneType, body, none⟩

/-- The single main declaration is present in the ordered list of checker bodies. -/
theorem declBodies_main (prog : Program) (body : List Stmt) (phase : Phase)
    (fs : prog.funs = [mainDecl body]) (order : prog.declOrder = [.func 0]) :
    declBodies prog false phase = [("main", fun st => checkFun prog false phase st (mainDecl body))] := by
  simp [declBodies, fs, order, mainDecl]

/-- On a program containing only main, the type phase checks main's body. -/
theorem checkTypes_main {prog : Program} (body : List Stmt) (ss : prog.structs = [])
    (fs : prog.funs = [mainDecl body]) (order : prog.declOrder = [.func 0])
    {missing : List Rejection} (ht : checkTypes prog false = .ok missing) :
    ∃ r, checkFun prog false .type .ends (mainDecl body) = .ok r := by
  cases hc : checkFun prog false .type .ends (mainDecl body) with
  | ok r => exact ⟨r, rfl⟩
  | error err =>
    unfold mainDecl at hc
    unfold checkTypes at ht
    simp [order, ss, fs, checkDistinct, mainDecl, checkSignature, hc, located,
      bind, Except.bind, pure, Except.pure, Except.mapError, throw, throwThe] at ht

/-- The flow pass cannot succeed when its full check of main fails. -/
theorem checkFlow_main {prog : Program} (body : List Stmt)
    (fs : prog.funs = [mainDecl body]) (order : prog.declOrder = [.func 0])
    {missing : List Rejection} (hf : checkFlow prog false missing = .ok ()) :
    ∃ r, checkFun prog false .flow .ends (mainDecl body) = .ok r := by
  cases hc : checkFun prog false .flow .ends (mainDecl body) with
  | ok r => exact ⟨r, rfl⟩
  | error err =>
    unfold checkFlow at hf
    rw [declBodies_main prog body .flow fs order] at hf
    cases hm : missing.find? (fun r => r.decl == "main") <;>
      simp [hc, hm, bind, Except.bind, pure, Except.pure] at hf
    cases uses : checkFun prog false .flow .uses (mainDecl body) <;>
      cases err <;> simp [uses, Except.mapError] at hf

/-- A successful phase checked the entire body from its empty parameter frame. -/
theorem checkFun_main_block {prog : Program} (body : List Stmt) (phase : Phase)
    {r : BodyResult} (hc : checkFun prog false phase .ends (mainDecl body) = .ok r) :
    ∃ st, (checkBlock prog (mainDecl body) body).run (mainStart phase) = .ok ((), st) := by
  cases hb : (checkBlock prog (mainDecl body) body).run (mainStart phase) with
  | ok pair => exact ⟨pair.2, rfl⟩
  | error err =>
    simp only [mainDecl, mainStart, StateT.run] at hb
    unfold checkFun checkBody at hc
    simp [mainDecl, checkSignature, checkDistinct, checkConventions, checkOrigin, hb,
      bind, Except.bind, pure, Except.pure, StateT.bind, StateT.run] at hc

/-- Both the type and the flow checker accept the complete block of an
accepted scalar main. -/
theorem accepted_main_blocks {prog : Program} (body : List Stmt)
    (ss : prog.structs = []) (fs : prog.funs = [mainDecl body])
    (accepted : checkProgram prog = .ok ()) :
    ∀ phase, phase = .type ∨ phase = .flow →
      ∃ st, (checkBlock prog (mainDecl body) body).run (mainStart phase) = .ok ((), st) := by
  have order := prog.declOrder_singleFun (mainDecl body) ss fs
  obtain ⟨missing, ht, hf⟩ := accepted_phases accepted
  intro phase hph
  rcases hph with rfl | rfl
  · obtain ⟨r, hr⟩ := checkTypes_main body ss fs order ht
    exact checkFun_main_block body .type hr
  · obtain ⟨r, hr⟩ := checkFlow_main body fs order hf
    exact checkFun_main_block body .flow hr

end MojoGrimoire.Soundness
