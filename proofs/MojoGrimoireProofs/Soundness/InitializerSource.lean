import MojoGrimoireProofs.Soundness.InitializerEffectCheck
import MojoGrimoireProofs.Soundness.ScalarControl
import MojoGrimoireProofs.Soundness.ScalarEval
import MojoGrimoireProofs.Soundness.StatementRefs

/-!
Scalar sources for initializer assignments and conditions. Their validation
derives its type, and so a guarantee for every matching input store, so both arms of an
alternative and even the body of a loop that runs zero times can be
validated before any particular execution is considered.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An integer, a Boolean or a scalar parameter of the initializer. -/
inductive InitializerAtom (ps : List Param) : Expr → Ty → Prop where
  | int (k : Int) : InitializerAtom ps (.int k) .int
  | bool (b : Bool) : InitializerAtom ps (.bool b) .bool
  | param {p : Param} (mem : p ∈ ps) (sc : scalarParam p = true) :
      InitializerAtom ps (.place (.var p.name)) p.ty

/-- Sources for a write to `self`. A struct construction is permitted
when the receiver is known to be empty. This makes the old target empty
even when it is a struct with storage for several fields. -/
inductive InitializerSource (prog : Program) (name : Name) (ps : List Param) : Bool → Expr → Ty → Prop where
  | atom {fresh e t} (a : InitializerAtom ps e t) : InitializerSource prog name ps fresh e t
  | read {fresh p t} (path : ReceiverField prog name p t) (scalar : t = .int ∨ t = .bool) :
      InitializerSource prog name ps fresh (.place p) t
  | effect {fresh e t}
      (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false)
      (expr : InitializerExpr prog name ps e) (scalar : t = .int ∨ t = .bool) :
      InitializerSource prog name ps fresh e t
  | construct {f args sd} (found : Check.Declares prog f sd)
      (unbound : (initializerPlaces prog name ps).lookup f = none) (fieldwise : fieldwiseStruct prog f sd = true)
      (len : args.length = sd.fields.length)
      (each : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → InitializerAtom ps a t) :
      InitializerSource prog name ps true (.call f args) (.struct f)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool} {p : Place} {e : Expr}
  {t : Ty} {s last : Check.State} {receiver : VarState}

/-- An atom is an expression of the shared grammar. -/
theorem InitializerAtom.operand (atom : InitializerAtom ps e t) : opExpr prog [] e = true := by
  cases atom <;> simp [opExpr]

/-- An atom has a scalar type. -/
theorem InitializerAtom.scalar (atom : InitializerAtom ps e t) : t = .int ∨ t = .bool := by
  cases atom with
  | int => exact .inl rfl
  | bool => exact .inr rfl
  | param _ sc => exact (scalarParam_parts sc).2

/-- The conditions on a struct built field by field are those of the shared
grammar. -/
theorem fieldwiseStruct_parts {f : Name} {sd : StructDecl} (found : Check.Declares prog f sd)
    (h : fieldwiseStruct prog f sd = true) : constructs prog f = true ∧ sd.init = none := by
  simp only [fieldwiseStruct, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨named, notMethod⟩, passed⟩, shown⟩, noInit⟩, fieldwise⟩, fields⟩ := h
  have first : prog.structs.find? (·.name == f) = some sd := found.1
  refine ⟨?_, noInit⟩
  simp only [constructs, first, Option.any_some, noInit, Bool.and_eq_true, Option.isNone_iff_eq_none]
  exact ⟨⟨named, notMethod⟩, ⟨passed, shown⟩, fieldwise, fields⟩

/-- Every source belongs to the shared grammar, and one of a scalar type to
its scalar expressions. -/
theorem InitializerSource.operand (source : InitializerSource prog name ps fresh e t) :
    ∃ P, opArg prog P e = true ∧ ((t = .int ∨ t = .bool) → opExpr prog P e = true) := by
  have scalar {P} (h : opExpr prog P e = true) : ∃ P, opArg prog P e = true ∧
      ((t = .int ∨ t = .bool) → opExpr prog P e = true) := ⟨P, opArg_of_expr h, fun _ => h⟩
  cases source with
  | atom a => exact scalar a.operand
  | effect _ expr _ => exact scalar expr.operand
  | @read _ p _ path type =>
    refine scalar (P := initializerPlaces prog name ps) ?_
    have root := placeRoot_of_fieldSteps path.steps
    have typed := path.typed
    cases p with
    | var x => exact absurd rfl (path.field x)
    | field q f =>
      rcases type with rfl | rfl <;> simp [opExpr, fieldRead, root, initializerPlaces, typed]
    | _ => cases root
  | @construct f args sd found other fieldwise len each =>
    obtain ⟨cons, noInit⟩ := fieldwiseStruct_parts found fieldwise
    refine ⟨[], ?_, by simp⟩
    have params : borrowParams prog f = [] := by simp [borrowParams, found.found, noInit]
    rw [opArg, ite_eq_left cons, params, opActuals_nil, opArgs_eq_all]
    simp only [List.lookup_nil, Option.isNone_none, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun a mem => ?_, by simp [noElementMut]⟩
    obtain ⟨u, paired⟩ := exists_zip_of_mem_left (ys := sd.fields.map (·.2)) (by simpa using len) mem
    exact opArg_of_expr (each a u paired).operand

/-- A source has a scalar type, or fills a field of an empty receiver with a
struct. -/
theorem InitializerSource.kind (source : InitializerSource prog name ps fresh e t) :
    (t = .int ∨ t = .bool) ∨ fresh = true ∧ ∃ f args, e = .call f args ∧ t = .struct f := by
  cases source with
  | atom a => exact .inl a.scalar
  | read _ scalar | effect _ _ scalar => exact .inl scalar
  | construct => exact .inr ⟨rfl, _, _, rfl, rfl⟩

/-- Every source admitted by the initializer rules is a value as the program
writes it, and no list literal. -/
theorem InitializerSource.plainValue (source : InitializerSource prog name ps fresh e t) :
    PlainValue e ∧ NoLiteral e := by
  cases source with
  | atom a => cases a <;> exact ⟨⟨nofun, rfl⟩, nofun⟩
  | read _ _ | construct => exact ⟨⟨nofun, rfl⟩, nofun⟩
  | effect _ expr _ => cases expr <;> exact ⟨⟨nofun, rfl⟩, nofun⟩

/-- A source is evaluated the same way where a literal would be built at
once. -/
theorem InitializerSource.built (source : InitializerSource prog name ps fresh e t) {m : Machine} {env : Env}
    {fuel : Nat} {post : Value → Array Value → Prop}
    (value : ∀ n < fuel, Executes (evalExpr prog n env e) m post) :
    ∀ n < fuel, Executes (evalExpr prog n env e true) m post := fun n lt => by
  rw [source.plainValue.1.standing source.plainValue.2]
  exact value n lt

/-- No place of a source is located by a call that returns a reference. -/
theorem InitializerSource.refs (source : InitializerSource prog name ps fresh e t) (tail : List (Name × Expr)) :
    e.refCalls tail = tail := by
  obtain ⟨P, arg, -⟩ := source.operand
  have plain := Untouched.opArgs_plain prog P [e] (params := []) (by simp [opActuals, arg])
  have plain : Untouched.plainExpr e = true := by simpa [Untouched.plainArgs] using plain
  exact Untouched.plainExpr_refs e plain tail

/-- A source is no head of a guarded block. -/
theorem InitializerSource.unguarded (source : InitializerSource prog name ps fresh e .bool) :
    guardedHead e = false ∧ ∀ g, (g == "$finally" || g == "$try" || g == "$cases") = true → e ≠ .call g [] := by
  obtain ⟨P, arg, expr⟩ := source.operand
  refine ⟨opExpr_unguarded (expr (.inr rfl)), ?_⟩
  rintro g inner rfl
  rw [(opArg_ordinary arg).block] at inner
  cases inner

/-- The condition of an `if` or a loop is no test of an error's type. -/
theorem InitializerSource.uncaught (source : InitializerSource prog name ps fresh e .bool) (ts : List Expr) :
    e ≠ .call "$catch" ts := by
  obtain ⟨P, arg, expr⟩ := source.operand
  exact opExpr_uncaught (expr (.inr rfl)) ts

/-- The target of an assignment does not change how a source is checked. -/
theorem InitializerSource.mode (source : InitializerSource prog name ps fresh e t) (p : Place) :
    checkExprAs prog false e false (some p) = checkExpr prog e ∧
      listUnknown e = false ∧ wrongIntLiteral e = none := by
  obtain ⟨P, arg, -⟩ := source.operand
  refine ⟨ScalarCheck.scalarExprModes arg false false _ false, ?_⟩
  cases e <;> first | exact ⟨rfl, rfl⟩ | simp [opArg, opExpr] at arg

/-- The state before evaluating a source or entering a block. -/
structure InitializerInput (prog : Program) (name : Name) (ps : List Param)
    (fresh : Bool) (paths : List Path) (rest : Env) (loc : Nat) (val : Value) (store : Array Value) : Prop where
  cells : ParamCells prog ps store rest
  away : ∀ b ∈ rest, b.2.ref.loc ≠ loc
  slot : store[loc]? = some val
  ready : ReceiverPathReady prog (.struct name) paths val
  empty : fresh = true → val.empty = true

/-- All smaller evaluations yield a whole value and affect only
ordinary scalar parameters among the old cells. -/
def InitializerValueRuns (prog : Program) (name : Name) (ps : List Param) (fresh : Bool)
    (paths : List Path) (e : Expr) (t : Ty) : Prop :=
  ∀ ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    InitializerInput prog name ps fresh paths rest loc val m.store →
    (val.empty = true ∨ t = .int ∨ t = .bool) ∧
    ∀ {fuel : Nat}, (OpFunctions prog → SafeCalls prog fuel) →
    ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) m
      (fun w store => WholeValue prog t w ∧ Overwrites rest m.store store)

/-- An atom is checked at its type in the frame of an initializer. -/
theorem InitializerAtom.checked (atom : InitializerAtom ps e t) (frame : ReceiverFrame name ps s receiver)
    (asRef : Bool) :
    CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) := by
  cases atom with
  | int k => rw [Check.checkExprAs_int]; exact CheckReads.pure _ (.int k)
  | bool b => rw [Check.checkExprAs_bool]; exact CheckReads.pure _ (.bool b)
  | param mem sc =>
    intro c u next ok
    have access := (paramState_scalar sc).2.2.1
    have scalar := (scalarParam_parts sc).2
    rw [← Check.paramState_ty] at scalar
    obtain ⟨rfl, rfl, init⟩ := checkedVariableAs (s := {s with changes := c}) (frame.mode.changes c)
      (frame.param mem) access scalar ok
    exact ⟨rfl, .var (frame.param mem) access scalar init⟩

/-- Every source is checked at its type. Validation only reads the frame,
whether or not the receiver is complete, and whether or not the statement
can be reached. -/
theorem InitializerSource.typed (source : InitializerSource prog name ps fresh e t)
    (fragment : OpFunctions prog)
    (params : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true) (frame : ReceiverFrame name ps s receiver) :
    CheckReads (checkExpr prog e) s (ScalarTypedAs prog (Strict s) s.vars e) := by
  change CheckReads (checkExprAs prog false e) s _
  cases source with
  | atom a => exact a.checked frame false
  | read path scalar =>
    apply (frame.read path scalar false).weaken
    rintro _ ⟨rfl, filled⟩
    exact .field frame.found (placeRoot_of_fieldSteps path.steps) ⟨.inr ⟨frame.out, filled⟩, name, frame.typed⟩
      path.field (by rw [frame.typed]; exact path.typed) scalar
  | effect ordinary expr _ => exact expr.checked fragment frame ordinary false
  | @construct f args sd found other fieldwise len each =>
    obtain ⟨cons, noInit⟩ := fieldwiseStruct_parts found fieldwise
    have ordinary := constructs_ordinary cons
    have atoms : ∀ a ∈ args, ∃ u, InitializerAtom ps a u := by
      intro a mem
      obtain ⟨u, paired⟩ := exists_zip_of_mem_left (ys := sd.fields.map (·.2)) (by simpa using len) mem
      exact ⟨u, each a u paired⟩
    obtain ⟨sd', found', ⟨-, noViews, sig⟩ | ⟨_, init, -⟩⟩ := constructSig cons
    case inr => cases found.unique found'; rw [noInit] at init; cases init
    cases found.unique found'
    rw [Check.checkExprAs_plainCall prog false args false none false ordinary (fragment.2.2.2.refs f)]
    dsimp only
    split
    all_goals (apply CheckReads.bind (resolveCalleeReads prog f _ s); intro _ _)
    all_goals (try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _))
    all_goals
      apply CheckReads.bind (requireInPlaceReads _ _ s)
      intro _ _
      apply CheckReads.bind (rejectCalledVar_unbound prog f _ fun w mem eq =>
        .inl (frame.scalar params mem (by rwa [eq])).2)
      intro _ unbound
      rw [sig]
      dsimp only
      have plain : ∀ prm ∈ sd.fields.map (fun d => (⟨.owned, d.1, d.2⟩ : Param)), holdsPointer prm.ty = false := by
        intro prm mem
        obtain ⟨d, field, rfl⟩ := List.mem_map.mp mem
        exact (noViews d field).2
      refine CheckReads.bind (checkOptionsReads prog f _ s) fun _ _ => ?_
      rw [Check.settledSig_plain prog none _ (holdsPointer_struct ordinary.unheld) plain, pure_bind]
      refine (sigCallReads (P := []) frame.mode fragment ordinary _
        ⟨fun w mem => .inl (frame.noAlias w mem), frame.origins, fun a prm mem => .inr
          ⟨opArg_of_expr (atoms a (List.of_mem_zip mem).1).choose_spec.operand, fun m => by
            obtain ⟨d, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).2
            cases m⟩, fun _ _ _ named => by simp at named⟩ rfl
        (fun prm mem => by
          obtain ⟨d, field, rfl⟩ := List.mem_map.mp mem
          exact ArgParam.owned rfl (noViews d field))
        (opActuals_of_args (by
          rw [opArgs_eq_all, List.all_eq_true]
          exact fun a mem => opArg_of_expr (atoms a mem).choose_spec.operand) _)
        _ (callFit_noIndex _ _) _ _ false false (NoMutableElement.owned (by
          intro prm mem
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
          rfl))
        (fun a mem _ k ref => (atoms a mem).choose_spec.checked (frame.booked k) ref)
        (fun a mem _ q i eq => by subst eq; exact nomatch (atoms _ mem).choose_spec)).weaken ?_
      rintro _ ⟨rfl, arity, typed, -⟩
      exact .construct found cons noInit unbound (by simpa using arity) (typed_fields typed)

/-- A typed source runs to a whole value of its type from every store that
the receiver and its parameters describe. Evaluating it may overwrite
ordinary scalar parameter cells, but leaves the receiver in place. -/
theorem ReceiverFrame.runs (frame : ReceiverFrame name ps s receiver) (ok : checkProgram prog = .ok ())
    (fragment : OpFunctions prog) (structs : PlainStructs prog)
    (params : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (typed : ScalarTyped prog s.vars e t) (kind : (t = .int ∨ t = .bool) ∨ fresh = true ∧ ∃ f args, e = .call f args ∧ t = .struct f) :
    InitializerValueRuns prog name ps fresh receiver.uninit e t := by
  intro m rest loc val input
  refine ⟨kind.elim .inr fun h => .inl (input.empty h.1), ?_⟩
  intro fuel calls n lt
  have locals := frame.operands ok (noDeinit_of fragment.1) structs params input.cells input.away input.slot input.ready
  have safe := (calls fragment).mono (Nat.le_of_lt lt)
  rcases kind with scalar | ⟨-, S, args, rfl, rfl⟩
  · have run := evalScalarTyped typed (scalar.imp_right Or.inl) n m safe locals
    exact run.value.weaken fun _ _ ⟨w, grown⟩ =>
      ⟨.scalar (w.scalar scalar), Overwrites.withoutReceiver grown input.slot input.ready⟩
  · cases n with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalExpr]
      apply Executes.nested 1
      apply ((evalTyped typed).2 S rfl k m (safe.mono (Nat.le_succ k)) locals).1.bind
      rintro _ _ ⟨⟨w, rfl, whole⟩, grown⟩
      exact Executes.pure ⟨whole, Overwrites.withoutReceiver grown input.slot input.ready⟩

/-- Every validated source of a reachable statement evaluates to a whole
value of the target type. -/
theorem InitializerSource.checked (source : InitializerSource prog name ps fresh e t)
    (ok : checkProgram prog = .ok ()) (fragment : OpFunctions prog) (structs : PlainStructs prog)
    (params : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (frame : ReceiverFrame name ps s receiver) :
    CheckReads (checkExpr prog e) s (fun actual => ScalarCheck.fixedTy actual = true ∧
      (Strict s → actual = t → InitializerValueRuns prog name ps fresh receiver.uninit e t)) :=
  (source.typed fragment params frame).weaken fun _ typed => ⟨ScalarCheck.typed_fixed typed,
    fun strict eq => frame.runs ok fragment structs params (by rw [← eq]; exact typed.strict strict) source.kind⟩

/-- So does a condition, and one whose outcome the checker knows gives that outcome. -/
theorem InitializerSource.tested (source : InitializerSource prog name ps fresh e t)
    (ok : checkProgram prog = .ok ()) (fragment : OpFunctions prog) (structs : PlainStructs prog)
    (params : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (frame : ReceiverFrame name ps s receiver) :
    CheckReads (checkExpr prog e) s (fun actual =>
      (Strict s → actual = t → InitializerValueRuns prog name ps fresh receiver.uninit e t) ∧
        ((∀ b, canTake e b = true) ∨ ∃ b, canTake e b = true ∧ GivesBool prog e b)) :=
  (source.typed fragment params frame).weaken fun _ typed =>
    ⟨fun strict eq => frame.runs ok fragment structs params (by rw [← eq]; exact typed.strict strict) source.kind,
      decidedTest typed⟩

/-- At smaller fuel a condition gives a Boolean, which is the one it states
when it is a literal, and affects only ordinary scalar parameters. -/
def InitializerTestRuns (prog : Program) (name : Name) (ps : List Param) (fresh : Bool)
    (paths : List Path) (c : Expr) : Prop :=
  ∀ ⦃m : Machine⦄ ⦃rest : Env⦄ ⦃loc : Nat⦄ ⦃val : Value⦄,
    InitializerInput prog name ps fresh paths rest loc val m.store →
    ∀ {fuel : Nat}, (OpFunctions prog → SafeCalls prog fuel) →
    ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) c) m
      (fun w store => (∃ b, w = .bool b ∧ canTake c b = true) ∧ Overwrites rest m.store store)

theorem InitializerValueRuns.test {paths : List Path} {c : Expr}
    (run : InitializerValueRuns prog name ps fresh paths c .bool)
    (decided : (∀ b, canTake c b = true) ∨ ∃ b, canTake c b = true ∧ GivesBool prog c b) :
    InitializerTestRuns prog name ps fresh paths c := by
  intro m rest loc val input fuel calls n lt
  rcases decided with free | ⟨b, takes, runs⟩
  · refine ((run input).2 calls n lt).weaken fun w store ⟨whole, grown⟩ => ?_
    cases whole.toScalar (.inr rfl) with
    | bool b => exact ⟨⟨b, rfl, free b⟩, grown⟩
  · apply (runs _ m n).1.executes.weaken
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨⟨b, rfl, takes⟩, .refl _ _⟩

/-- A validated initializer condition keeps the frame, and at a reachable
statement it gives a Boolean with the receiver and its pending paths
unchanged. -/
theorem InitializerSource.condition (source : InitializerSource prog name ps fresh e .bool)
    (ok : checkProgram prog = .ok ()) (fragment : OpFunctions prog) (structs : PlainStructs prog)
    (params : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (frame : ReceiverFrame name ps s receiver) (test : (checkCond prog e).run s = .ok ((), last)) :
    last = {s with changes := last.changes} ∧
      (Strict s → InitializerTestRuns prog name ps fresh receiver.uninit e) := by
  have check : CheckReads (checkCond prog e) s
      (fun _ => Strict s → InitializerTestRuns prog name ps fresh receiver.uninit e) := by
    unfold checkCond
    apply CheckReads.bind (source.tested ok fragment structs params frame)
    intro t ⟨run, decided⟩
    have need : CheckReads (expect .bool t) s
        (fun _ => Strict s → InitializerTestRuns prog name ps fresh receiver.uninit e) :=
      (ScalarCheck.expectBool t).weaken fun _ eq strict => (run strict eq).test decided
    dsimp only
    split
    · split
      · exact CheckReads.bind (CheckReads.fail _) fun _ (f : False) => f.elim
      · exact need
    · exact need
  exact check s.changes () last test

end MojoGrimoire.Soundness
