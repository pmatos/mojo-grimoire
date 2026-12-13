import MojoGrimoire.Check.ListMethods
import MojoGrimoire.Soundness.ListMethodRun
import MojoGrimoire.Soundness.ListIndexCheck
import MojoGrimoire.Soundness.ListLenCheck
import MojoGrimoire.Soundness.StructArgument
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoGrimoire.Soundness.ScalarCheckState

/-! A scalar list local supplies the receiver and element type
for `append` and both `pop` forms. Index operands have type `Int`. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarCheck

/-- The location that an operand passes to a generic parameter only reads
the frame. -/
theorem fillLocReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} {a : Expr}
    (fragment : OpFunctions prog) (h : opArg prog P a = true) :
    CheckReads (fillLoc prog a) s (fun _ => True) := by
  cases a with
  | place p =>
    simp only [fillLoc]
    exact CheckReads.bind (passedPlaceReads prog s .read p) fun _ _ => CheckReads.pure _ trivial
  | transfer p => simp only [fillLoc]; exact CheckReads.pure _ trivial
  | _ => simp only [fillLoc]; exact (nonPlaceLoc fragment h (by simp) .read []).weaken fun _ _ => trivial

/-- The location that a generic parameter passes only reads the frame. -/
theorem genericLocsReads {prog : Program} {P : List (Name × Ty)} {s : Check.State} (t : Ty) (m : Name)
    {args : List Expr} (fragment : OpFunctions prog) (fields : ∀ e ∈ args, opArg prog P e = true) :
    CheckReads (genericLocs prog t m args) s (fun _ => True) := by
  unfold genericLocs
  split
  · split
    · exact fillLocReads fragment (fields _ (by simp))
    · exact CheckReads.pure _ trivial
  · exact CheckReads.pure _ trivial

/-- Checking a list mutation reads the frame, requires the list already
initialized on a live flow path, and gives what checking its arguments
establishes. Only the list root is recorded as changed by the method. -/
theorem methodCall_listReads {prog : Program} {s : Check.State} {x name : Name} {v : VarState} {u r : Ty}
    {args : List Expr} {params : List Param} {generic ref : Bool} {P : List (Name × Ty)}
    {Q : List (List Place × Nat) → Prop} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (whole : Check.RefFacts.VarOrigins s.vars) (found : s.vars.find? (·.name == x) = some v)
    (access : ScalarAccess v.access) (parameter : ∀ prm ∈ params, ArgParam prog prm)
    (fields : ∀ e ∈ args, opArg prog P e = true)
    (changed : changedArgs prog (⟨.mutable, "self", .list u⟩ :: params) (.place (.var x) :: args) = pure [.var x])
    (typing : CheckM Unit) (check : Fit → CheckM (List (List Place × Nat)))
    (checked : ∀ fit, CheckReads (check fit) s Q) (notOperator : BinOp.ofMethod name = none)
    (plain : sliced name = none) :
    CheckReads (methodCall prog ref (.var x) (.list u) name args
      ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩ typing check) s
      (fun t => t = r ∧ (v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) ∧ ∃ ks, Q ks) := by
  have noDrops : ∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post := by
    intro a mem inner pre early post eq
    subst eq
    simpa [opArg, opExpr] using fields (.withDrops inner pre early post) mem
  rw [Check.methodCall_listRoot prog ref x name args u r params generic typing check notOperator noDrops
    (fun a mem p => opArg_not_transfer (fields a mem) p) plain]
  apply CheckReads.bind (passedPlaceReads prog s .mutable (.var x))
  intro recv _
  apply CheckReads.bind (P := fun _ => True) (by
    unfold methodLocs
    exact CheckReads.bind (scalarLocationArgs (P := P) fragment params args parameter fun a mem => .inl (fields a mem)) fun _ _ =>
      CheckReads.bind (genericLocsReads _ name fragment fields) fun _ _ => CheckReads.pure _ trivial)
  intro locs _
  let fit := if overloaded (.list u) name then Fit.overload (getterName name) else .call
  have passed : CheckReads (passPlace prog fit name .mutable (.list u) (.var x)) s
      (fun _ => v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) := by
    rw [Check.passPlace_mutable]
    have read := listVarReads (prog := prog) mode found access
    rw [scalarCheckVariableRead] at read
    apply CheckReads.bind read
    rintro _ ⟨rfl, init⟩
    apply CheckReads.bind (requireMutableReads (.var x) fit s)
    intro _ change
    exact (expectSame fit (.list u) v.ty).weaken fun _ _ => ⟨canChange_readOnly (change v found), init⟩
  have arguments : CheckReads (do
      deferMatch (misfitRest typing (check fit)) (passPlace prog fit name .mutable (.list u) (.var x))
      let k ← mark
      pure (k, ← check fit)) s
      (fun pair => (v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) ∧ Q pair.2) := by
    apply CheckReads.bind (passed.agrees (deferMatch_agrees _ _))
    intro _ init
    apply CheckReads.bind (markReads s)
    intro k _
    apply CheckReads.bind (checked fit)
    intro ks typed
    exact CheckReads.pure _ ⟨init, typed⟩
  have ordered : CheckReads (Check.callOrder typing (arityMisfit fit name params.length args.length) (recv :: locs) do
      deferMatch (misfitRest typing (check fit)) (passPlace prog fit name .mutable (.list u) (.var x))
      let k ← mark
      pure (k, ← check fit)) s
      (fun pair => (v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) ∧ Q pair.2) := by
    intro c a s' ok
    exact arguments c a s' (CallInput.order_ok _ _ _ _ _ _ _ ok)
  apply CheckReads.bind ordered
  rintro ⟨k, ks⟩ ⟨init, typed⟩
  apply CheckReads.bind (recheckLocsReads prog s (([.var x], k) :: ks))
  intro _ _
  simp only [ScalarStmtCheck.printLiterals (P := P) prog args _ (fun e mem => .inl (fields e mem)),
    changed, pure_bind, List.forIn_cons, List.forIn_nil, bind_assoc]
  have plain : PlainVar s.vars x := fun w seen => by rw [found] at seen; cases seen; exact access.notAlias
  exact CheckReads.bind (changePlaceReads prog s x whole plain) fun _ _ =>
    CheckReads.pure _ ⟨rfl, init, ks, typed⟩


/-- A built-in list method accepts one scalar expression per parameter
and requires its receiver to be initialized on a live flow path. -/
theorem checkedListRootMethod {prog : Program} {s : Check.State} {x name : Name} {v : VarState} {u r : Ty}
    {args : List Expr} {params : List Param} {generic ref : Bool} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (found : s.vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (list : v.ty = .list u)
    (known : methodSig prog (.list u) name args.length =
      .ok ⟨some ⟨.mutable, "self", .list u⟩, params, r, none, generic⟩)
    (parameter : ∀ prm ∈ params, ArgParam prog prm)
    (convention : ∀ prm ∈ params, prm.conv = .read ∨ prm.conv = .owned)
    (fields : ∀ e ∈ args, opArg prog P e = true)
    (typed : ∀ a ∈ args, ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (notOperator : BinOp.ofMethod name = none) (plain : sliced name = none) :
    CheckReads (checkExprAs prog ref (.method (.var x) name args)) s
      (fun t => t = r ∧ (v.access ≠ .readOnly ∧ (Strict s → initialized v.uninit [] = true)) ∧ args.length = params.length ∧
        ∀ a prm, (a, prm) ∈ args.zip params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) := by
  intro c t s' ok
  rw [Check.checkExprAs_listRoot (s := {s with changes := c}) ref found list known plain] at ok
  have changed : changedArgs prog (⟨.mutable, "self", .list u⟩ :: params) (.place (.var x) :: args) =
      pure [.var x] := by
    rw [Check.changedArgs_cons, Check.changedArgs_readOwned prog params args convention]
    rfl
  have noMutable : NoMutableElement args params := by
    intro a prm mem mutable
    rcases convention prm (List.of_mem_zip mem).2 with conv | conv <;> simp_all
  let check fit := checkArgs prog fit name .value params args params.length args.length
  have checked fit := ScalarCheck.scalarArguments fragment locals fit name .value params.length args.length
    params args parameter fields noMutable typed
  have facts := methodCall_listReads (v := v) (r := r) (generic := generic) (ref := ref)
    mode fragment locals.varOrigins found access parameter fields changed (ownArgs prog args) check checked notOperator plain c t s' ok
  obtain ⟨state, type, init, _, length, argument, _, _⟩ := facts
  exact ⟨state, type, init, length, argument⟩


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
    (parameter : ∀ u, ∀ prm ∈ params u, ArgParam prog prm)
    (convention : ∀ u, ∀ prm ∈ params u, prm.conv = .read ∨ prm.conv = .owned)
    (fields : ∀ e ∈ args, opExpr prog P e = true ∧ opListUses prog L R e = true)
    (notOperator : BinOp.ofMethod name = none) (plain : sliced name = none) :
    CheckReads (checkExprAs prog ref (.method (.var x) name args)) s
      (fun t => ∃ u, t = result u ∧ ListReceiver (Strict s) s.vars x u ∧ args.length = (params u).length ∧
        ∀ a prm, (a, prm) ∈ args.zip (params u) → ScalarTypedAs prog (Strict s) s.vars a prm.ty) := by
  cases found : s.vars.find? (·.name == x) with
  | none =>
    intro c t s' ok
    rw [Check.checkExprAs_methodVarMissing ref args (s := {s with changes := c}) found] at ok
    cases ok
  | some v =>
    have nameV : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, u, list, scalar⟩ :=
      locals.list (List.mem_of_find?_eq_some found) (nameV ▸ inL) (by rwa [nameV])
    refine (checkedListRootMethod mode fragment locals found access list (known u) (parameter u) (convention u)
      (fun e mem => opArg_of_expr (fields e mem).1) (fun e mem ref => ?_) notOperator plain).weaken ?_
    · exact checkedScalarExpr mode fragment noTemps locals (fields e mem).1 (fields e mem).2 ref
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
    (fun _ => .noneType) false mode fragment locals noTemps inL notP (fun _ => rfl) (fun u prm mem => ?_)
    (fun u prm mem => ?_) (fun a mem => ?_) rfl rfl).weaken ?_
  · rw [List.mem_singleton.mp mem]
    exact .owned rfl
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
    inL notP (fun _ => rfl) (by simp) (by simp) (by simp) rfl rfl).weaken ?_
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
    id true mode fragment locals noTemps inL notP (fun _ => rfl) (fun u prm mem => ?_)
    (fun u prm mem => ?_) (fun a mem => ?_) rfl rfl).weaken ?_
  · rw [List.mem_singleton.mp mem]
    exact .scalar rfl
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
