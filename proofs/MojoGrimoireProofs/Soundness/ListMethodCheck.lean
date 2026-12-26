import MojoGrimoireProofs.Check.ListMethods
import MojoGrimoireProofs.Soundness.ListMethodRun
import MojoGrimoireProofs.Soundness.ListIndexCheck
import MojoGrimoireProofs.Soundness.ListLenCheck
import MojoGrimoireProofs.Soundness.StructArgument
import MojoGrimoireProofs.Soundness.CallFinish
import MojoGrimoireProofs.Soundness.ScalarPrintCheck
import MojoGrimoireProofs.Soundness.ScalarCheckState

/-! A scalar list local supplies the receiver and element type
for `append` and both `pop` forms. Index operands have type `Int`. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck

/-- Checking a list mutation reads the frame, requires the list already
initialized on a live flow path, and gives what checking its arguments
establishes. Only the list root is recorded as changed by the method. -/
theorem methodCall_listReads {prog : Program} {s : Check.State} {x name : Name} {v : VarState} {u r : Ty}
    {args : List Expr} {params : List Param} {generic ref : Bool} {P : List (Name × Ty)}
    {Q : List (List Place × Nat) → Prop} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (whole : Check.RefFacts.VarOrigins s.vars) (found : s.vars.find? (·.name == x) = some v)
    (list : v.ty = .list u) (noView : isView (.list u) = false) (access : ScalarAccess v.access) (parameter : ∀ prm ∈ params, ArgParam prog prm)
    (fields : ∀ e ∈ args, opArg prog P e = true)
    (changed : changedArgs prog (⟨.mutable, "self", .list u⟩ :: params) (.place (.var x) :: args) = pure [.var x])
    (typing : CheckM Unit) (check : Fit → CheckM (List (List Place × Nat)))
    (checked : ∀ fit, indexFit fit = false → ∀ k, CheckReads (check fit) (booked s k) Q) (plain : Check.PlainListMethod name)
    (noMethod : calleeMethod name = none) (evidence : lacksEvidence prog (.list u) name args.length = false) :
    CheckReads (methodCall prog ref (.var x) (.list u) name args
      ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩ typing check) s
      (fun t => t = r ∧ (v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) ∧ ∃ ks, Q ks) := by
  have places : ∀ a ∈ args, opArg prog P a = true ∨ ∃ p, a = .place p := fun a mem => .inl (fields a mem)
  have noDrops : ∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post :=
    fun a mem inner pre early post => (opArg_forms (fields a mem)).2.2.2.2.1 _ _ _ _
  have clean : gettersHaveCleanup prog args = false :=
    scalarGettersCleanup prog
      (opActuals_of_args ((opArgs_eq_all prog P args).trans (List.all_eq_true.mpr fields)) [])
  rw [Check.methodCall_listRoot prog ref x name args u r params generic typing check plain noMethod
    (list ▸ whole.plain v (List.mem_of_find?_eq_some found) : holdsPointer (.list u) = false) evidence
    (fun prm mem => Check.reachesNothing_of (parameter prm mem).2.2.2 (parameter prm mem).2.2.1) (fragment.2.2.2.refs name) clean noDrops
    (scalarTakenArgs params places)]
  apply CheckReads.bind (CheckReads.ofReadOnly (Check.passedPlace_readonly prog .mutable (.var x)) s)
  intro recv _
  apply CheckReads.bind (scalarLocationArgs (P := P) fragment params args parameter places)
  intro locs _
  dsimp only
  have taken := plain.fit u
  generalize callFit (.list u) name = fit at taken ⊢
  have booking : ({s with slotted := true, slotFrom := s.deferred.size, owed := false} : Check.State) =
      booked s ⟨true, s.deferred.size, s.standing, false⟩ := rfl
  have passed (k : Booking) : CheckReads (passPlace prog fit name .mutable (.list u) (.var x)) (booked s k)
      (fun _ => v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) := by
    have bare : holdsPointer (.list u) = false := list ▸ whole.plain v (List.mem_of_find?_eq_some found)
    rw [Check.passPlace_mutable _ _ _ noView bare]
    have read := listVarReads (s := booked s k) (prog := prog) ⟨mode.phase, mode.quiet⟩ found access
    rw [scalarCheckVariableRead] at read
    apply passedReads fun t s r h => failsNext (fun _ => Check.expectBound_pointer (target := .list u) h bare nofun) s r
    apply CheckReads.bind read
    rintro _ ⟨rfl, init⟩
    apply CheckReads.bind (P := fun _ => v.access.canChange = true)
      (ScalarCheck.requirePassedMutReads name (.inl (list ▸ noView))
        (ScalarCheck.requireMutableArg_direct prog fit (p := .var x) nofun nofun ▸
          (requireMutableReads (.var x) fit (booked s k)).weaken fun _ change => change v found))
    intro _ change
    exact (CheckReads.ofReadOnly (Check.RefFacts.expectBound_readonly prog fit _ _) _).weaken fun _ _ => ⟨canChange_readOnly change, init⟩
  apply CheckReads.operation (P := fun pair => (v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) ∧ Q pair.2)
  · rw [booking]
    apply CheckReads.bind (CheckReads.rejectMisfit _ _ _)
    intro _ _
    apply CheckReads.bind (P := fun pair : Nat × List (List Place × Nat) =>
      (v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) ∧ Q pair.2)
    · apply CheckReads.bind ((passed _).agrees (deferMatch_agrees _ _))
      intro _ init
      apply CheckReads.bind (markReads _)
      intro k _
      apply CheckReads.bind (checked fit taken _)
      intro ks typed
      exact CheckReads.pure _ ⟨init, typed⟩
    · intro pair facts
      apply CheckReads.bind (CheckReads.ofReadOnly (Check.exclusive_readonly _) _)
      intro _ _
      exact CheckReads.pure _ facts
  rintro ⟨k, ks⟩ ⟨init, typed⟩
  dsimp only
  refine markedReads (s := {s with slotFrom := s.deferred.size, owed := false}) mode.quiet
    (fun _ _ _ ok => by cases ok; exact ⟨s.raising, rfl⟩) (P := fun _ => True) (fun b => ?_) fun _ _ => ?_
  · exact CheckReads.bind (recheckLocsReads prog _ (([.var x], k) :: ks)) fun _ _ =>
      scalarRecheckLiterals prog _ args _ places
  rw [changed, pure_bind]
  have still : ∀ a ∈ Expr.place (.var x) :: args, getterOperand prog a = false ∧
      ∀ q i, a = .place (.index q i) → getterCall prog i = false := by
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨by rw [getterOperand] <;> first | rfl | (intros; contradiction), fun _ _ eq => by cases eq⟩
    · exact (actualStill (.inl (fields a mem))).2
  have record : CheckReads (recordCall prog false name (.place (.var x) :: args)
      (.arguments (⟨.mutable, "self", .list u⟩ :: params) false) [.var x])
      {s with slotFrom := s.deferred.size, owed := false} (fun _ => True) := by
    unfold recordCall
    apply CheckReads.bind (CheckReads.get _)
    intro _ _
    refine CheckReads.unlessBind (CheckReads.rejectOwed _) ?_
    apply CheckReads.bind (settleStill still _ (Nat.le_refl _))
    intro _ _
    apply CheckReads.bind (CheckReads.get _)
    intro st _
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    apply CheckReads.bind (claimReads prog (Nat.le_refl _))
    intro _ _
    have plain : PlainVar s.vars x := fun w seen => by rw [found] at seen; cases seen; exact access.notAlias
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
    exact CheckReads.bind (changePlaceReads prog _ x whole plain) fun _ _ => CheckReads.pure _ trivial
  apply CheckReads.bind record
  intro _ _
  apply CheckReads.bind (recheckIntElemArgsReads prog _ params args ks places)
  intro _ _
  exact CheckReads.pure _ ⟨rfl, init, ks, typed⟩


/-- A built-in list method accepts one scalar expression per parameter
and requires its receiver to be initialized on a live flow path. -/
theorem checkedListRootMethod {prog : Program} {s : Check.State} {x name : Name} {v : VarState} {u r : Ty}
    {args : List Expr} {params : List Param} {generic ref : Bool} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (list : v.ty = .list u) (noView : isView (.list u) = false)
    (known : methodSig prog (.list u) name args.length =
      .ok ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩)
    (result : holdsPointer r = false)
    (parameter : ∀ prm ∈ params, ArgParam prog prm ∧ ∀ u, prm.ty ≠ .struct u)
    (convention : ∀ prm ∈ params, prm.conv = .read ∨ prm.conv = .owned)
    (fields : ∀ e ∈ args, opArg prog P e = true)
    (typed : ∀ a ∈ args, ∀ k ref, CheckReads (checkExprAs prog ref a) (booked s k) (ScalarTypedAs prog (Strict s) s.vars a))
    (ordinary : OrdinaryCallee name) (plain : Check.PlainListMethod name) :
    CheckReads (checkExprAs prog ref (.method (.var x) name args)) s
      (fun t => t = r ∧ (v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) ∧ args.length = params.length ∧
        ∀ a prm, (a, prm) ∈ args.zip params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) := by
  intro c t s' ok
  rw [Check.checkExprAs_listRoot (s := {s with changes := c}) ref plain found list known] at ok
  obtain ⟨_, _, options, ok⟩ := CallInput.bind_success ok
  cases checkOptions_readonly prog _ args _ _ _ options
  rw [Check.settledSig_plain prog _ _ result fun prm mem => (parameter prm mem).1.2.2.2, pure_bind] at ok
  have changed : changedArgs prog (⟨.mutable, "self", .list u⟩ :: params) (.place (.var x) :: args) =
      pure [.var x] := by
    rw [Check.changedArgs_cons, Check.changedArgs_readOwned prog params args convention]
    rfl
  have noMutable : NoMutableElement args params := by
    intro a prm mem mutable
    rcases convention prm (List.of_mem_zip mem).2 with conv | conv <;> simp_all
  let check fit := checkArgs prog fit name .value params args params.length args.length
  have checked : ∀ fit, indexFit fit = false → ∀ k, CheckReads (check fit) (booked s k) (fun _ => args.length = params.length ∧
      ∀ a prm, (a, prm) ∈ args.zip params → ScalarTypedAs prog (Strict s) s.vars a prm.ty ∧
        (prm.conv = .mutable → ∃ x, a = .place (.var x)) ∧ MutArgChangeable s.vars a prm) := fun fit taken k =>
    ScalarCheck.scalarArguments (s := booked s k) fragment locals fit ordinary .value nofun
    params.length args.length params args (fun prm mem => (parameter prm mem).1)
    (fun prm mem => (parameter prm mem).2) fields noMutable (fun a mem k' ref => typed a mem k' ref) taken
  have facts := methodCall_listReads (v := v) (r := r) (generic := generic) (ref := ref)
    mode fragment locals.varOrigins found list noView access (fun prm mem => (parameter prm mem).1) fields changed (ownArgs prog args) check checked plain ordinary.noMethod
    (Check.lacksEvidence_scalar prog (locals.listScalar (List.mem_of_find?_eq_some found) list) name _) c t s' ok
  obtain ⟨state, type, init, _, length, argument⟩ := facts
  exact ⟨state, type, init, length, fun a prm mem => (argument a prm mem).1⟩


/-- The check for a change to a list local gets its list type from the
frame and checks each supplied scalar argument. -/
theorem checkedListMethodLocal {prog : Program} {s : Check.State} {x name : Name}
    {args : List Expr} {ref : Bool} {L R : List Name} {P : List (Name × Ty)}
    (params : Ty → List Param) (result : Ty → Ty) (generic : Bool)
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (inL : x ∈ L) (notP : P.lookup x = none)
    (known : ∀ u, methodSig prog (.list u) name args.length =
      .ok ⟨some ⟨.mutable, "self", .list u⟩, params u, result u, none, generic⟩)
    (plainResult : ∀ u, (u = .int ∨ u = .bool) → holdsPointer (result u) = false)
    (parameter : ∀ u, (u = .int ∨ u = .bool) → ∀ prm ∈ params u, ArgParam prog prm ∧ ∀ u, prm.ty ≠ .struct u)
    (convention : ∀ u, ∀ prm ∈ params u, prm.conv = .read ∨ prm.conv = .owned)
    (fields : ∀ e ∈ args, opExpr prog P e = true ∧ opListUses prog L R e = true)
    (ordinary : OrdinaryCallee name) (plain : Check.PlainListMethod name) :
    CheckReads (checkExprAs prog ref (.method (.var x) name args)) s
      (fun t => ∃ u, t = result u ∧ ListReceiver (Strict s) s.vars x u ∧ args.length = (params u).length ∧
        ∀ a prm, (a, prm) ∈ args.zip (params u) → ScalarTypedAs prog (Strict s) s.vars a prm.ty) := by
  cases found : s.vars.find? (·.name == x) with
  | none =>
    intro c t s' ok
    obtain ⟨err, fails⟩ := Check.checkExprAs_methodVarMissing (prog := prog) (name := name) ref args (s := {s with changes := c}) found
    rw [fails] at ok
    cases ok
  | some v =>
    have nameV : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, u, list, scalar⟩ :=
      locals.list (List.mem_of_find?_eq_some found) (nameV ▸ inL) (by rwa [nameV])
    refine (checkedListRootMethod mode fragment locals found access list (by rcases scalar with rfl | rfl <;> rfl) (known u) (plainResult u scalar)
      (parameter u scalar) (convention u)
      (fun e mem => opArg_of_expr (fields e mem).1) (fun e mem k ref => ?_) ordinary plain).weaken ?_
    · exact checkedScalarExpr (s := booked s k) ⟨mode.phase, mode.quiet⟩ fragment noTemps locals (fields e mem).1 (fields e mem).2 ref
    · exact fun _ ⟨type, init, length, typed⟩ => ⟨u, type, ⟨v, found, access, list, scalar, init⟩, length, typed⟩

/-- The append method takes one scalar of the receiver's element type and
returns no value. -/
theorem checkedAppend {prog : Program} {s : Check.State} {x : Name} {e : Expr}
    {ref : Bool} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (inL : x ∈ L) (notP : P.lookup x = none) (expr : opExpr prog P e = true) (uses : opListUses prog L R e = true) :
    CheckReads (checkExprAs prog ref (.method (.var x) "append" [e])) s
      (fun t => t = .noneType ∧ ∃ u, ListReceiver (Strict s) s.vars x u ∧ ScalarTypedAs prog (Strict s) s.vars e u) := by
  refine (checkedListMethodLocal (name := "append") (args := [e]) (fun u => [⟨.owned, "value", u⟩])
    (fun _ => .noneType) false mode fragment locals noTemps inL notP (fun u => Check.methodSig_append prog u 1)
    (fun _ _ => rfl)
    (fun u elem prm mem => ?_)
    (fun u prm mem => ?_) (fun a mem => ?_) append_ordinary Check.append_plain).weaken ?_
  · rw [List.mem_singleton.mp mem]
    exact ⟨.owned rfl (by rcases elem with rfl | rfl <;> exact ⟨rfl, rfl⟩), by rcases elem with rfl | rfl <;> exact nofun⟩
  · rw [List.mem_singleton.mp mem]
    exact .inr rfl
  · rw [List.mem_singleton.mp mem]
    exact ⟨expr, uses⟩
  · rintro _ ⟨u, rfl, receiver, _, typed⟩
    exact ⟨rfl, u, receiver, typed e ⟨.owned, "value", u⟩ (by simp)⟩

/-- The no-argument pop returns a scalar of the receiver's element type. -/
theorem checkedPopLast {prog : Program} {s : Check.State} {x : Name}
    {ref : Bool} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (inL : x ∈ L) (notP : P.lookup x = none) :
    CheckReads (checkExprAs prog ref (.method (.var x) "pop" [])) s
      (ListReceiver (Strict s) s.vars x) := by
  refine (checkedListMethodLocal (name := "pop") (args := []) (fun _ => []) id true mode fragment locals noTemps
    inL notP (fun u => Check.methodSig_pop prog u 0)
    (by rintro u (rfl | rfl) <;> rfl) (by simp) (by simp) (by simp) pop_ordinary
    Check.pop_plain).weaken ?_
  rintro _ ⟨_, rfl, receiver, _, _⟩
  exact receiver

/-- The indexed pop takes an Int and returns a scalar of the receiver's
element type. -/
theorem checkedPopIndex {prog : Program} {s : Check.State} {x : Name} {e : Expr}
    {ref : Bool} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (inL : x ∈ L) (notP : P.lookup x = none) (expr : opExpr prog P e = true) (uses : opListUses prog L R e = true) :
    CheckReads (checkExprAs prog ref (.method (.var x) "pop" [e])) s
      (fun t => ListReceiver (Strict s) s.vars x t ∧ ScalarTypedAs prog (Strict s) s.vars e .int) := by
  refine (checkedListMethodLocal (name := "pop") (args := [e]) (fun _ => [⟨.read, "i", .int⟩])
    id true mode fragment locals noTemps inL notP (fun u => Check.methodSig_pop prog u 1)
    (by rintro u (rfl | rfl) <;> rfl)
    (fun u elem prm mem => ?_)
    (fun u prm mem => ?_) (fun a mem => ?_) pop_ordinary Check.pop_plain).weaken ?_
  · rw [List.mem_singleton.mp mem]
    exact ⟨.scalar rfl, nofun⟩
  · rw [List.mem_singleton.mp mem]
    exact .inl rfl
  · rw [List.mem_singleton.mp mem]
    exact ⟨expr, uses⟩
  · rintro _ ⟨_, rfl, receiver, _, typed⟩
    exact ⟨receiver, typed e ⟨.read, "i", .int⟩ (by simp)⟩


/-- A pop grammar expression checks to a mutation yielding the list's
scalar element type. -/
theorem checkedOpListPop {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)} {e : Expr}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (h : opListPop prog L R P e = true) (ref : Bool) :
    CheckReads (checkExprAs prog ref e) s (ListMutation prog (Strict s) s.vars e) := by
  unfold opListPop at h
  split at h
  · simp only [Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at h
    exact (checkedPopLast mode fragment locals.access locals.noTemps h.1 h.2).weaken
      fun _ receiver => .popLast receiver
  · simp only [Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨list, notP⟩, index⟩, uses⟩ := h
    exact (checkedPopIndex mode fragment locals.access locals.noTemps list notP index uses).weaken
      fun _ ⟨receiver, typed⟩ => .popIndex receiver typed
  · cases h

/-- Each admitted list mutation checks as an expression with the
appropriate type and initialized list receiver on a live path. -/
theorem checkedOpListMutation {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)} {e : Expr}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (h : opListMutation prog L R P e = true) (ref : Bool := false) :
    CheckReads (checkExprAs prog ref e) s (ListMutation prog (Strict s) s.vars e) := by
  unfold opListMutation at h
  split at h
  · simp only [Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨list, notP⟩, expr⟩, uses⟩ := h
    apply (checkedAppend mode fragment locals.access locals.noTemps list notP expr uses).weaken
    intro t facts
    obtain ⟨result, _, receiver, typed⟩ := facts
    subst t
    exact .append receiver typed
  · exact checkedOpListPop mode fragment locals h ref

end MojoGrimoire.Soundness
