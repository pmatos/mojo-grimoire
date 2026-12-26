import MojoGrimoireProofs.Check.ErrorEdges
import MojoGrimoireProofs.Soundness.ScalarMutCheck
import MojoGrimoireProofs.Soundness.ScalarCheckOperand

/-!
What the checker does once the arguments of a call of the fragment are
checked: it reads them again, as places that the call must still find
readable, leaves by the edge of an error if the callee may raise one, and
records the variables passed `mut` as changed. No getter waits for the
call, since the fragment has none, so its steps end nothing and claim no
change, and no element is stored back but that of an `Int`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- An operation that may only mark its statement leaves it by the edge of its
error, and with no clause of a `try` around it, that changes nothing. So what
the checker does before the edge and after it reads the state. -/
theorem markedReads {α β : Type} {s : Check.State} {P : α → Prop} {Q : β → Prop}
    (quiet : errorEdges s = (false, [], builtinErrorType, false)) {mark : CheckM Unit}
    (marks : ∀ (c : ChangeLog) (u : Unit) (out : Check.State), mark.run {s with changes := c} = .ok (u, out) →
      ∃ b, out = {s with changes := c, raising := b})
    {x : CheckM α} {f : α → CheckM β} (before : ∀ b, CheckReads x {s with raising := b} P)
    (after : ∀ a, P a → CheckReads (f a) s Q) :
    CheckReads (do mark; let a ← x; leaveEdge; f a) s Q := by
  obtain ⟨raising, tries, -, -⟩ := errorEdges_quiet quiet
  intro c b out ok
  obtain ⟨_, s1, first, ok⟩ := Check.CallInput.bind_success ok
  obtain ⟨a, s2, ran, ok⟩ := Check.CallInput.bind_success ok
  obtain ⟨u, s3, left, ok⟩ := Check.CallInput.bind_success ok
  obtain ⟨b, marked⟩ := marks _ _ _ first
  rw [marked] at ran
  obtain ⟨kept, pa⟩ := before b c a s2 ran
  have clear : s2.tries = [] := by rw [kept]; exact tries
  have back : s3 = {s with changes := s2.changes} := by
    rw [Check.leaveEdge_ok clear left, kept, ← raising]
  rw [back] at ok
  exact after a pa s2.changes _ _ ok

/-- A call of a function that names no type of errors may raise one, and reads the
state too. -/
theorem raiseReads {α β : Type} {s : Check.State} {P : α → Prop} {Q : β → Prop}
    (quiet : errorEdges s = (false, [], builtinErrorType, false)) {prog : Program} {callee : Option FunDecl}
    (plain : ∀ fd, callee = some fd → namesNoError fd.raises = true)
    {x : CheckM α} {f : α → CheckM β} (before : ∀ b, CheckReads x {s with raising := b} P)
    (after : ∀ a, P a → CheckReads (f a) s Q) :
    CheckReads (do checkCallee prog callee; let a ← x; leaveEdge; f a) s Q :=
  markedReads quiet (fun c _ _ ok => Check.checkCallee_ok (s := {s with changes := c}) (errorEdges_quiet quiet).2.2.1
    (errorEdges_quiet quiet).2.2.2 plain ok) before after

/-- An ordinary callee of a program whose functions name no type of errors names
none itself. -/
theorem calleeErrors {prog : Program} {f : Name} (plain : PlainErrors prog) (ordinary : OrdinaryCallee f) (fd : FunDecl)
    (found : (match calleeStruct prog f with
      | some sd => sd.init
      | none => findCallee prog f) = some fd) : namesNoError fd.raises = true := by
  split at found
  · next sd struct =>
    rw [ordinary.struct] at struct
    simp only [findStruct] at struct
    split at struct
    · next first =>
      cases struct
      simpa [found] using (plain.2 _ (List.mem_of_find?_eq_some first)).1
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at struct
      obtain ⟨k, _, decl, first, selected⟩ := struct
      unfold StructDecl.variant at selected
      split at selected
      · next method =>
        cases selected
        cases found
        exact (plain.2 _ (List.mem_of_find?_eq_some first)).2 _ (List.mem_of_find?_eq_some method)
      · split at selected
        · cases selected; cases found
        · cases selected
  · unfold findCallee at found
    rw [ordinary.noMethod] at found
    split at found
    · next g function =>
      cases found
      simp only [findFun, ordinary.turns, Bool.not_false, ite_true, Option.orElse_eq_orElse, Option.orElse_eq_or,
        Option.or_none] at function
      exact plain.1 _ (List.mem_of_find?_eq_some function)
    · contradiction
    · cases found

/-- An argument of the fragment calls no getter that waits. -/
theorem scalarGetterCall {prog : Program} {P : List (Name × Ty)} {e : Expr} (h : opArg prog P e = true) :
    getterCall prog e = false := by
  cases e with
  | call f args => simp [getterCall, calleeOf?, (opArg_ordinary h).notLate prog]
  | withDrops inner pre early post => exact absurd rfl ((opArg_forms h).2.2.2.2.1 _ _ _ _)
  | temp x v => exact absurd rfl ((opArg_forms h).2.2.2.2.2 _ _)
  | _ => rfl

/-- Each argument of a call of the fragment is one, or a place of a struct
forwarded. -/
theorem opActuals_mem {prog : Program} {P : List (Name × Ty)} : ∀ {args : List Expr} {params : List Param},
    opActuals prog P args params = true → ∀ a ∈ args, opArg prog P a = true ∨ forwardPlace prog P a = true
  | [], _, _, _, mem => by cases mem
  | _ :: _, _, h, a, mem => by
    obtain ⟨head, tail⟩ := opActuals_cons h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head
    · exact opActuals_mem tail a mem

/-- No argument of a call of the fragment waits for the call, nor does the
index of an element that is one. -/
theorem actualStill {prog : Program} {P : List (Name × Ty)} {a : Expr}
    (h : opArg prog P a = true ∨ forwardPlace prog P a = true) :
    getterCall prog a = false ∧ getterOperand prog a = false ∧
      ∀ q i, a = .place (.index q i) → getterCall prog i = false := by
  rcases h with h | h
  · have still := scalarGetterCall h
    have forms := opArg_forms h
    refine ⟨still, ?_, ?_⟩
    · cases a with
      | withDrops inner pre early post => exact absurd rfl (forms.2.2.2.2.1 _ _ _ _)
      | list t es => exact absurd rfl (forms.2.2.1 _ _)
      | _ => rw [getterOperand] <;> first | exact still | (intros; contradiction)
    · rintro q i rfl
      rcases opArg_place h with ⟨x, steps, path⟩ | ⟨x, j, eq, index⟩
      · simp [fieldSteps] at path
      · cases eq
        exact scalarGetterCall (opArg_of_expr index)
  · obtain ⟨p, x, t, S, rfl, root, -⟩ := forwardPlace_parts h
    refine ⟨rfl, by rw [getterOperand] <;> first | rfl | (intros; contradiction), ?_⟩
    rintro q i eq
    cases eq
    cases root

/-- Operands have no steps when no getter among them waits, nor one in the
index of an element. -/
theorem settleStill {prog : Program} {s : Check.State} {args : List Expr}
    (still : ∀ a ∈ args, getterOperand prog a = false ∧ ∀ q i, a = .place (.index q i) → getterCall prog i = false)
    (order : LoadOrder) (none : s.deferred.size ≤ s.slotFrom) :
    CheckReads (settleSteps prog order args) s (fun _ => True) := by
  unfold settleSteps
  apply CheckReads.bindGet
  intro c
  dsimp only
  rw [ite_eq_right]
  · exact CheckReads.pure s trivial
  · have idle : decide (s.deferred.size > s.slotFrom) = false := decide_eq_false (by omega)
    rw [idle, Bool.false_or, List.any_eq_true]
    rintro ⟨a, mem, waits⟩
    obtain ⟨operand, index⟩ := still a mem
    rw [operand, Bool.false_or] at waits
    split at waits
    · rw [index _ _ rfl] at waits
      cases waits
    · cases waits

/-- The operands of a call of the fragment have no steps. -/
theorem settleReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {args : List Expr} {params : List Param}
    (fields : opActuals prog P args params = true) (order : LoadOrder) (none : s.deferred.size ≤ s.slotFrom) :
    CheckReads (settleSteps prog order args) s (fun _ => True) :=
  settleStill (fun a mem => (actualStill (opActuals_mem fields a mem)).2) order none

/-- No change waits for a call of the fragment. -/
theorem claimReads (prog : Program) {s : Check.State} (none : s.deferred.size ≤ s.slotFrom) :
    CheckReads (claimSlots prog) s (fun _ => True) := by
  unfold claimSlots
  apply CheckReads.bindGet
  intro c
  have empty : s.deferred.extract s.slotFrom s.deferred.size = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    simp
    omega
  simp only [empty]
  exact CheckReads.pure s trivial

/-- No argument of the fragment is stored back by a setter. -/
theorem scalarBackDrops {prog : Program} : ∀ (params : List Param) (args : List Expr),
    (∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post) →
    (∀ a ∈ args, getterCall prog a = false) → backDrops prog params args = pure ()
  | [], _, _, _ => by rw [backDrops]; intros; contradiction
  | _ :: _, [], _, _ => by rw [backDrops]; intros; contradiction
  | prm :: prms, a :: args, bare, still => by
    have none : loadsBack prog (some prm) a = false := by
      have here := still a (.head _)
      have bare := bare a (.head _)
      unfold loadsBack
      split
      · exact absurd rfl (bare _ _ _ _)
      · rw [Bool.and_eq_false_iff]
        right
        unfold getterCall at here
        rw [Option.any_eq_false] at here ⊢
        intro f callee
        simp [here f callee]
    rw [backDrops, scalarBackDrops prms args (fun b mem => bare b (.tail _ mem)) fun b mem => still b (.tail _ mem), none]
    rfl

/-- Checking again the literals among arguments of the fragment reads the
state: there are none. -/
theorem scalarRecheckLiterals {P : List (Name × Ty)} (prog : Program) (s : Check.State) :
    ∀ (args : List Expr) (ks : List Nat), (∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) →
      CheckReads (recheckLiterals prog args ks) s (fun _ => True)
  | a :: rest, k :: ks, fields => by
    have none : literalLocs prog a = pure [] := by
      rcases fields a (.head _) with field | ⟨p, rfl⟩
      · exact ScalarCheck.scalarLiteralLocs field
      · rfl
    rw [Check.recheckLiterals_cons prog a rest k ks none]
    exact scalarRecheckLiterals prog s rest ks fun b mem => fields b (.tail _ mem)
  | [], _, _ => by rw [Check.recheckLiterals_nil]; exact CheckReads.pure _ trivial
  | _ :: _, [], _ => by rw [Check.recheckLiterals_cons_nil]; exact CheckReads.pure _ trivial

/-- Arguments with no literal among them move nothing by one. -/
theorem builtMovesList_none : ∀ {args : List Expr}, (∀ a ∈ args, builtMoves a = []) → builtMovesList args = []
  | [], _ => by rw [builtMovesList]
  | a :: args, h => by
    rw [builtMovesList, h a (.head _), builtMovesList_none fun b mem => h b (.tail _ mem)]
    rfl

/-- A call of the fragment moves none of its arguments. -/
theorem scalarTakenArgs {prog : Program} {P : List (Name × Ty)} (params : List Param) {args : List Expr}
    (places : ∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p) : takenArgs params args = [] := by
  have noTransfer : ∀ a ∈ args, ∀ p, a ≠ .transfer p := by
    rintro a mem p rfl
    rcases places _ mem with h | ⟨p, eq⟩
    · exact (opArg_forms h).2.2.2.1 _ rfl
    · cases eq
  unfold takenArgs
  rw [Check.consumedArgs_of_noTransfer params args noTransfer, builtMovesList_none, List.append_nil]
  intro a mem
  rcases places a mem with h | ⟨p, rfl⟩
  · have forms := opArg_forms h
    cases a with
    | withDrops inner pre early post => exact absurd rfl (forms.2.2.2.2.1 _ _ _ _)
    | list t es => exact absurd rfl (forms.2.2.1 _ _)
    | temp x v => exact absurd rfl (forms.2.2.2.2.2 _ _)
    | _ => rw [builtMoves] <;> (intros; contradiction)
  · rw [builtMoves] <;> (intros; contradiction)

/-- Once the arguments of a call of the fragment are checked, finishing the
call reads the state and gives the signature's result: every variable passed
`mut` is recorded as changed, which invalidates nothing. -/
theorem finishReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {f : Name} {args : List Expr}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (ordinary : OrdinaryCallee f) (sig : Signature)
    (shapes : ∀ v ∈ s.vars, CallShape v.access) (whole : Check.RefFacts.VarOrigins s.vars)
    (origin : sig.origin = none) (params : ∀ prm ∈ sig.params, ArgParam prog prm)
    (fields : opActuals prog P args sig.params = true) (idle : s.deferred.size ≤ s.slotFrom) (asRef late : Bool)
    (passed : PassedShapes args sig.params) (ks : List (List Place × Nat)) :
    CheckReads (finishCall prog asRef late f sig args ks) s (fun t => t = sig.result) := by
  have all := opActuals_mem fields
  have places : ∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p := fun a mem =>
    (all a mem).imp_right fun h => by
      obtain ⟨p, _, _, _, eq, -⟩ := forwardPlace_parts h
      exact ⟨p, eq⟩
  have noDrops : ∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post := by
    rintro a mem inner pre early post rfl
    rcases places _ mem with h | ⟨p, eq⟩
    · exact (opArg_forms h).2.2.2.2.1 _ _ _ _ rfl
    · cases eq
  have taken := scalarTakenArgs sig.params places
  have prepared := Check.prepareArgs_plain prog (fun prm mem => (params prm mem).2.2.2) args
  have reached := Check.reachedByCall_plain prog f
    (fun prm mem => Check.reachesNothing_of (params prm mem).2.2.2 (params prm mem).2.2.1) args
  rw [Check.finishCall_eq prog asRef late sig args ks ordinary]
  simp only [Check.loadedArgs_ordinary prog ordinary, pure_bind, prepared, reached, List.append_nil,
    Check.finishGetterLoads_clean prog _ _ (scalarGettersCleanup prog fields),
    Check.forM_checkArgLiteralDrops_other prog args noDrops, taken, List.forIn_nil,
    scalarBackDrops sig.params args noDrops fun a mem => (actualStill (all a mem)).1,
    Check.refResult_none prog asRef args origin]
  refine raiseReads mode.quiet (calleeErrors fragment.2.2.1 ordinary) (P := fun _ => True) (fun b => ?_) fun _ _ => ?_
  · rw [Check.recheckArgs_eq]
    exact CheckReads.bind (recheckLocsReads prog _ ks) fun _ _ => scalarRecheckLiterals prog _ args _ places
  apply CheckReads.bind (scalarChangedArgs (s := s) fragment sig.params args params places)
  intro qs hqs
  rw [hqs passed]
  apply CheckReads.bind (CheckReads.rejectOwed s)
  intro _ _
  apply CheckReads.bind (settleReads fields _ idle)
  intro _ _
  apply CheckReads.bind (claimReads prog idle)
  intro _ _
  apply CheckReads.bind (CheckReads.forIn_unit _ _ fun q mem => ?_)
  rotate_left
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact CheckReads.bind (changeVarReads prog s x shapes whole) fun _ _ => CheckReads.pure _ trivial
  intro _ _
  apply CheckReads.bind (recheckIntElemArgsReads prog s sig.params args ks places)
  intro _ _
  have notInst : s.phase ≠ .inst := by rcases mode.phase with h | h <;> rw [h] <;> intro e <;> cases e
  apply CheckReads.bind (P := fun _ => True) fun c _ out ok => by
    cases Check.instCall_run prog f (s := {s with changes := c}) notInst ok
    exact ⟨rfl, trivial⟩
  intro _ _
  exact CheckReads.pure _ rfl

end ScalarCheck

end MojoGrimoire.Soundness
