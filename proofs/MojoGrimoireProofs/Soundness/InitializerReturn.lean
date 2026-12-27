import MojoGrimoireProofs.Check.InitializerLifetime
import MojoGrimoireProofs.Soundness.InitializerControl
import MojoGrimoireProofs.Soundness.InitializerFlow
import MojoGrimoireProofs.Soundness.InitializerParamCheck
import MojoGrimoireProofs.Soundness.InitializerReplace
import MojoGrimoireProofs.Soundness.ListMethodFrame

/-!
A return of a value replaces the receiver. The evaluation obligation
depends on the order of the replacement. The lifetime of the old
receiver, in either order, follows from the actual root end test.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open ScalarStmtCheck

/-- After a successful value check, evaluation at smaller fuel supplies
a whole replacement. The receiver may already have been cleared. -/
def ReplacementValue (prog : Program) (name : Name) (ps : List Param)
    (fresh : Bool) (paths : List Path) (e : Expr) : Prop :=
  ∀ ⦃store : Array Value⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    InitializerInput prog name ps fresh paths rest loc val store →
    ∀ {fuel : Nat}, InitializerCalls prog name fuel →
    ∀ (state : Machine) (left : Value), EndedReceiver val left → state.store =
        (if aliasesSelf [] e then store else store.setIfInBounds loc left) →
      ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) state
        (fun w store => WholeValue prog (.struct name) w ∧ Overwrites rest state.store store)

variable {prog : Program} {fd : FunDecl} {name x : Name} {ps : List Param} {fresh : Bool}
    {s last : Check.State} {v : VarState} {e : Expr}

/-- A return of a value in an initializer assigns it to the receiver and
leaves. -/
theorem checkedValueReturn {t : Ty} (signature : fd.params = ⟨.out, "self", t⟩ :: ps)
    (result : fd.result = .noneType) (origin : fd.origin = none)
    (ok : (checkStmt prog fd (.ret (some e))).run s = .ok ((), last)) :
    ∃ mid, (checkAssign prog (.var "self") e).run s = .ok ((), mid) ∧ (leaveReturn prog).run mid = .ok ((), last) := by
  rw [checkStmt] at ok
  · unfold checkSimple at ok
    simp only [origin] at ok
    split at ok
    · obtain ⟨_, _, _, rest⟩ := bind_ok ok
      obtain ⟨_, _, thrown, _⟩ := bind_ok rest
      exact nomatch thrown
    · simp only [result, signature, List.head?_cons, Option.any_some, beq_self_eq_true, Bool.and_self, ite_true] at ok
      obtain ⟨⟨⟩, mid, assign, leave⟩ := bind_ok ok
      exact ⟨mid, assign, leave⟩
  all_goals simp

/-- The root end test justifies the conditional drop in both orders
of a value return. The code after it is unreachable, and is checked with
the receiver filled. -/
theorem ValidInitializer.replace {tail : List Stmt} {again : Bool} (setting : InitializerSetting prog ps)
    (later : ValidInitializer prog fd name ps again tail)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps)
    (result : fd.result = .noneType) (origin : fd.origin = none)
    (plain : PlainValue e ∧ NoLiteral e) (refs : ∀ tail, e.refCalls tail = tail)
    (mode : checkExprAs prog false e false (some (.var "self")) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (checked : ∀ ⦃s : Check.State⦄ ⦃v : VarState⦄, ReceiverFrame name ps s v →
      CheckReads (checkExpr prog e) s (fun actual => ScalarCheck.fixedTy actual = true ∧
        (Strict s → actual = .struct name → ReplacementValue prog name ps fresh v.uninit e))) :
    ValidInitializer prog fd name ps fresh (.ret (some e) :: tail) := by
  intro s last v frame linked block
  obtain ⟨mid, step, rest⟩ := checkBlock_step (errorEdges_quiet frame.quiet).1 (errorEdges_quiet frame.quiet).2.2.2 (by simp [Stmt.refCalls, refs]) block
  obtain ⟨t, assign, leave⟩ := checkedValueReturn signature result origin step
  obtain ⟨-, ⟨-, value⟩, -, updated, c, u, ended⟩ := assignedDirect (p := .var "self") (steps := []) (u := v.ty)
    (frame.reset _).found (by simp [frame.out]) (by simp [frame.out]) (by rw [frame.typed]; rfl) rfl rfl
    (frame.reset _).origins mode noList wrong (fun _ h => h.1) (checked ((frame.reset _).booked _)) assign
  have filled : ReceiverFrame name ps t (receiverAssigned prog v []) :=
    (frame.reset _).set rfl rfl rfl (receiverAssigned_still frame.still) updated
  obtain ⟨final, -⟩ := leftBody filled.alone leave
  generalize mid.changes = k at final
  subst mid
  obtain ⟨dead, w, lastFrame, lastLinked, paths, -⟩ := later
    (by exact filled.record rfl rfl rfl rfl) (assigned_linked setting.ok setting.structs.named linked (q := []) trivial) rest
  have dead : last.live = false := by rw [dead]; rfl
  refine ⟨by rw [dead, fallsBlock, falls]; simp, w, lastFrame, lastLinked,
    PendingWithin.trans (fun _ mem => initPart_covered mem) paths, fun live => ?_⟩
  have allow := receiverMayEnd_of_part (s := {s with changes := c}) frame.named linked live frame.flow frame.ending ended
  intro n refs m rest loc val calls input prior
  exact (execInitializerReturn (aliases := []) (tail := tail) plain setting.params setting.noDeinit setting.structs
    frame.unique input.cells input.away input.slot (prior allow)
    (value ⟨live, frame.flow⟩ frame.typed input calls)).weaken fun _ _ h => h.elim

/-- Copying a variable succeeds at a reachable statement only after an
initialization test at its root. A copy changes no bindings, and nothing else
when the variable's type leads to no other. -/
theorem copyVarReads {w : VarState} (found : s.vars.find? (·.name == x) = some w)
    (out : ∀ os m o i, w.access ≠ .alias os m o i) (single : ∀ os, w.access ≠ .iteratorArray os) (nowhere : reachesNothing w.ty = true) :
    CheckReads (checkExpr prog (.copy (.var x))) s
      (fun u => u = w.ty ∧ (Strict s → initialized w.uninit [] = true)) := by
  have found' : ∀ c, ({s with changes := c} : Check.State).vars.find? (·.name == x) = some w := fun _ => found
  change CheckReads (checkExprAs prog false (.copy (.var x))) s _
  rw [checkExprAs]
  apply CheckReads.bind (P := fun _ => True)
  · unfold rejectNoneCopy
    apply CheckReads.bind (P := fun _ => True)
    · refine CheckReads.ofRun (a := ()) (fun c => ?_) trivial
      show ((do if (← findVar x).isNone && namesType prog x && copyingOf prog (namedTy x) != .none then
        throw (.arityMismatch "copy" 1 0)) : CheckM Unit).run _ = _
      rw [ScalarCheck.bindOk (a := some w) _ (by rw [← found' c]; rfl)]
      rfl
    intro _ _
    apply CheckReads.bind (P := fun _ => True)
    · refine CheckReads.ofRun (a := ()) (fun c => ?_) trivial
      exact Check.rejectLackedCall_found prog "copy" (found' c)
    intro _ _
    apply CheckReads.bind (P := fun _ => True)
      (CheckReads.catchAll (placeTyReads prog s (.var x)) fun _ => CheckReads.pure _ trivial)
    intro _ _
    exact CheckReads.rejectMisfit _ _ s
  intro _ _
  apply CheckReads.bind (checkIndicesFields prog s (p := .var x) (steps := []) rfl)
  intro _ _
  apply CheckReads.bind (P := fun u => u = w.ty ∧ (Strict s → initialized w.uninit [] = true))
  · rw [Check.readPlace_eq]
    apply CheckReads.bind (CheckReads.ofRun (fun c => placeTy_found (found' c)) rfl)
    rintro _ rfl
    refine CheckReads.bind (P := fun _ => Strict s → initialized w.uninit [] = true)
      (fun c a next ok => ?_) fun _ ready => CheckReads.pure _ ⟨rfl, ready⟩
    exact requireInitPhase w (.var x) c a next
      (Check.requireReadable_init (s := {s with changes := c}) (p := .var x) found out single ok)
  rintro _ ⟨rfl, ready⟩
  apply CheckReads.bind (P := fun u => u = w.ty ∧ (Strict s → initialized w.uninit [] = true))
  · unfold requireCopyable
    apply CheckReads.bind (CheckReads.get _)
    intro _ _
    split
    · exact CheckReads.fail _
    split
    · exact CheckReads.fail _
    · exact CheckReads.pure _ ⟨rfl, ready⟩
  rintro _ ⟨rfl, ready⟩
  rw [Check.reachWhen_plain prog nowhere]
  exact CheckReads.pure _ ⟨rfl, ready⟩

/-- Without a copy initializer, copying a variable reads its value. -/
theorem evalCopyVar {t : Ty} {env : Env} {b : Binding} {w : Value} {m : Machine} (structs : PlainStructs prog)
    (lookup : env.lookup x = some b) (whole : WholeValue prog t w) (read : ReadOnly (readRef b.ref) m w) (n : Nat) :
    ReadOnly (evalExpr prog n env (.copy (.var x))) m w := by
  cases n with
  | zero => exact ReadOnly.out _ _
  | succ k =>
    exact ReadOnly.nested 1 ((variableResult lookup prog k m).bind
      (read.bind (copiedWhole (fun sd mem => (structs.noInits sd mem).1) whole k _ m)))

/-- A copy of the complete receiver is evaluated before the drop.
A copy of another parameter still sees that parameter after the drop. -/
theorem ReceiverFrame.copyReplacement (ok : checkProgram prog = .ok ()) (structs : PlainStructs prog)
    (frame : ReceiverFrame name ps s v) (source : x = "self" ∨ ⟨.read, x, .struct name⟩ ∈ ps) :
    CheckReads (checkExpr prog (.copy (.var x))) s (fun actual => ScalarCheck.fixedTy actual = true ∧
      (Strict s → actual = .struct name → ReplacementValue prog name ps fresh v.uninit (.copy (.var x)))) := by
  rcases source with rfl | mem
  · apply (copyVarReads (prog := prog) frame.found (by simp [frame.out]) (by simp [frame.out])
      (by rw [frame.typed]; exact reachesNothing_of frame.bare rfl)).weaken
    rintro _ ⟨rfl, filled⟩
    refine ⟨by rw [frame.typed]; simp [ScalarCheck.fixedTy, frame.bare], fun strict _ => ?_⟩
    have filled := filled strict
    intro store rest loc val input fuel calls state left ended same n _
    simp [aliasesSelf, exprReads, placeReads] at same
    obtain ⟨w, get, whole⟩ := input.ready.read (path := []) ok structs .nil filled
    cases get
    have lookup : (receiverEnv name loc rest).lookup "self" =
        some ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩ := rfl
    exact Gives.exec ⟨_, whole, evalCopyVar structs lookup whole (readReceiver (by rw [same]; exact input.slot) whole) n⟩
  · apply (copyVarReads (prog := prog) (frame.param mem) (Check.paramState_notAlias _ (frame.views _ mem).1)
      (by simp [paramState, paramState.fixed]) (by rw [paramState_ty]; exact reachesNothing_of frame.bare rfl)).weaken
    rintro _ ⟨rfl, -⟩
    refine ⟨by rw [paramState_ty]; simp [ScalarCheck.fixedTy, frame.bare], fun _ _ => ?_⟩
    intro store rest loc val input fuel calls state left ended same n _
    have cells : ParamCells prog ps state.store rest := by
      rw [same]
      split
      · exact input.cells
      · exact input.cells.setReceiver input.away _
    obtain ⟨b, w, lookup, part, whole⟩ := cells.receiverValue frame.unique mem name loc
    have whole := whole.whole (by simp)
    refine Gives.exec ⟨w, whole, evalCopyVar structs lookup whole ?_ n⟩
    · obtain ⟨_, slot, inner⟩ := Option.bind_eq_some_iff.mp part
      exact (inspectPart slot inner).readRef whole.initialized _

end MojoGrimoire.Soundness
