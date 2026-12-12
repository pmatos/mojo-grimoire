import MojoGrimoire.Check.InitializerReturn
import MojoGrimoire.Soundness.InitializerReplace
import MojoGrimoire.Soundness.InitializerFlow

/-!
A return of a value replaces the receiver. The evaluation obligation
depends on the order of the replacement. The lifetime of the old
receiver, in either order, follows from the actual root end test.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- After a successful value check, evaluation at smaller fuel supplies
a whole replacement. The receiver may already have been cleared. -/
def ReplacementValue (prog : Program) (name : Name) (ps : List Param)
    (fresh : Bool) (paths : List Path) (e : Expr) : Prop :=
  ∀ ⦃store : Array Value⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    InitializerInput prog name ps fresh paths rest loc val store →
    ∀ {fuel : Nat}, InitializerCalls prog name fuel →
    ∀ state : Machine, state.store =
        (if aliasesSelf [] e then store else store.setIfInBounds loc (clearedReceiver val)) →
      ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) state
        (fun w store => WholeValue prog (.struct name) w ∧ Overwrites rest state.store store)

variable {prog : Program} {fd : FunDecl} {name x : Name} {ps : List Param} {fresh : Bool}
    {s : Check.State} {v : VarState} {e : Expr}

/-- The root end test justifies the conditional drop in both orders
of a value return. No path or lifetime obligation flows to a suffix. -/
theorem ValidInitializer.replace {tail : List Stmt} (unreachable : StaysDead prog fd tail)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (result : fd.result = .noneType) (origin : fd.origin = none)
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog)
    (mode : checkExprAs prog false e false (some (.var "self")) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (checked : ∀ ⦃s : Check.State⦄ ⦃v : VarState⦄, ReceiverFrame name ps s v →
      CheckReads (checkExpr prog e) s (fun actual => actual = .struct name →
        ReplacementValue prog name ps fresh v.uninit e)) :
    ValidInitializer prog fd name ps fresh (.ret (some e) :: tail) := by
  intro s last v frame linked block
  obtain ⟨mid, step, rest⟩ := checkBlock_step block
  have params : fd.params = ⟨.out, "self", v.ty⟩ :: ps := by rw [frame.typed, signature]
  have target : CheckReads (placeTy prog (.var "self")) {s with changes := []} (· = v.ty) :=
    CheckReads.ofRun (fun c => placeTy_found (s := {s with changes := c}) frame.found) rfl
  obtain ⟨left, value, c, t, ended⟩ := checkStmt_initializerReturn
    (P := fun actual => actual = .struct name → ReplacementValue prog name ps fresh v.uninit e)
    params result origin frame.reset.found frame.out frame.reset.origins mode noList wrong
    (fun mid => ScalarAssign.assignmentValueReads target (checked frame.reset)
      (by intro t _; rw [frame.typed]; cases t <;> rfl) [] () mid) step
  have dead := unreachable left rest
  have allow := receiverMayEnd_of_part (s := {s with changes := c}) linked
    frame.strict.1 frame.strict.2 frame.ending ended
  refine ⟨dead, v, fun h => (by cases dead.symm.trans h), linked,
    fun p mem => ⟨p, mem, List.prefix_refl p⟩, ?_⟩
  intro n refs m rest loc val calls input prior
  exact (execInitializerReturn (aliases := []) (tail := tail) each noDeinit frame.unique
    input.cells input.away input.slot (prior allow) (value frame.typed input calls)).weaken fun _ _ h => h.elim

/-- Copying a variable succeeds only after an initialization test
at its root. A copy changes no bindings. -/
theorem copyVarReads {w : VarState} (strict : Strict s)
    (found : s.vars.find? (·.name == x) = some w)
    (out : ∀ os m o i, w.access ≠ .alias os m o i) :
    CheckReads (checkExpr prog (.copy (.var x))) s (fun _ => initialized w.uninit [] = true) := by
  intro c u last ok
  rw [Check.checkExpr_asValue] at ok
  have passed := checkExprAs_copyVar (s := {s with changes := c}) found out ok
  exact requireInitLive strict w (.var x) c () _ passed

/-- A copy of the complete receiver is evaluated before the drop.
A copy of another parameter still sees that parameter after the drop. -/
theorem ReceiverFrame.copyReplacement (ok : checkProgram prog = .ok ())
    (frame : ReceiverFrame name ps s v) (source : x = "self" ∨ ⟨.read, x, .struct name⟩ ∈ ps) :
    CheckReads (checkExpr prog (.copy (.var x))) s (fun _ =>
      ReplacementValue prog name ps fresh v.uninit (.copy (.var x))) := by
  rcases source with rfl | mem
  · apply (copyVarReads (prog := prog) frame.strict frame.found (by simp [frame.out])).weaken
    intro _ filled store rest loc val input fuel calls state same n _
    simp [aliasesSelf, exprReads, placeReads] at same
    obtain ⟨w, get, whole⟩ := input.ready.read (path := []) ok .nil filled
    cases get
    have lookup : (receiverEnv name loc rest).lookup "self" =
        some ⟨⟨loc, []⟩, false, .struct name, false⟩ := rfl
    refine Gives.exec ⟨_, whole, ?_⟩
    cases n with
    | zero => exact ReadOnly.out _ _
    | succ k =>
      exact ReadOnly.nested 1 ((readVariableRef lookup prog k state).bind
        (readReceiver (by rw [same]; exact input.slot) whole))
  · apply (copyVarReads (prog := prog) frame.strict (frame.param mem) (paramState_notAlias _)).weaken
    intro _ _ store rest loc val input fuel calls state same n _
    have cells : ParamCells prog ps state.store rest := by
      rw [same]
      split
      · exact input.cells
      · exact input.cells.setReceiver input.away _
    obtain ⟨b, w, lookup, part, whole⟩ := cells.receiverValue frame.unique mem name loc
    have whole := whole.whole (by simp)
    refine Gives.exec ⟨w, whole, ?_⟩
    cases n with
    | zero => exact ReadOnly.out _ _
    | succ k =>
      apply ReadOnly.nested 1
      apply (readVariableRef lookup prog k state).bind
      obtain ⟨_, slot, inner⟩ := Option.bind_eq_some_iff.mp part
      unfold readRef readValue
      apply (inspectPart slot inner).bind
      simp only [whole.initialized, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ReadOnly.pure _ _

end MojoGrimoire.Soundness
