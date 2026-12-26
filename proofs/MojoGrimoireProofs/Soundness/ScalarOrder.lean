import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.LoadFirst
import MojoGrimoireProofs.Soundness.ScalarArgs
import MojoGrimoireProofs.Check.EnvCases

/-!
The order in which operands and arguments are evaluated and read, stated
over the machines that the runs of an operation's parts leave: the store
and the lines printed. A variable operand is located, not read
(`operandVar`); an operand that is no place and is not a subscript read
late is evaluated at once, the calls in it with their effects
(`operandNow`), which, when no call in it runs code of a struct, is
every operand that is no place.
An arithmetic or comparison operator evaluates its left operand, then its
right one from the machine the left one leaves, and reads both from the
machine the right one leaves. `and` and `or` read their left operand
once it is evaluated, before the right one runs, which runs only when
the left one does not decide. A call evaluates its arguments left to
right, each from the machine the one before it leaves, reads them from
the machine the last one leaves, and runs the function from there.
The reads change nothing, so the order among them does not show.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An operand that a read gives, with no change, as `operandValue`
says: a scalar value, or a part of a cell, a field or an element, that
holds a scalar. -/
def Loads (store : Array Value) (o : Operand) : Prop :=
  ∃ t, OperandAt store t o ∧ (t = .int ∨ t = .bool)

/-- Reading an operand that loads gives its value and changes nothing. -/
theorem Loads.read {m : Machine} {o : Operand} (h : Loads m.store o) (prog : Program) (fuel : Nat)
    (env : Env) : ReadOnly (loadOperand prog fuel env o) m (operandValue m.store o) :=
  let ⟨_, typed, _⟩ := h
  typed.loadExact prog fuel env

/-- An operand that is no place, literal or transfer, reads nothing late and
is as the program writes it, is evaluated at once, the calls in it with
their effects, and gives what it evaluates to. -/
theorem operandNow {prog : Program} {env : Env} {e : Expr} (n : Nat) (notPlace : ∀ p, e ≠ .place p)
    (notList : ∀ t es, e ≠ .list t es) (notTransfer : ∀ p, e ≠ .transfer p)
    (notDrops : ∀ e' pre early post, e ≠ .withDrops e' pre early post)
    (late : Interp.lateCall prog e = none) (element : Interp.lateElem prog env e = none) :
    evalOperand prog (n + 1) env e = nested 1 (do pure (Operand.ofResult (← evalResult prog n env e))) := by
  cases e
  case place p => exact absurd rfl (notPlace p)
  case list t es => exact absurd rfl (notList t es)
  case transfer p => exact absurd rfl (notTransfer p)
  case withDrops e' pre early post => exact absurd rfl (notDrops e' pre early post)
  all_goals simp only [evalOperand, element, Expr.asTransfer, Expr.movedApart?, late]

/-- Reading the two operands of an operator, when both load, gives their
values, and changes nothing. -/
theorem loadPair_loads {m : Machine} {x y : Operand} (hx : Loads m.store x) (hy : Loads m.store y)
    (prog : Program) (n : Nat) (env : Env) (call : GetterCall) (lit : Bool) :
    ReadOnly (loadPair call (loadOperand prog n env) lit x y) m (operandValue m.store x, operandValue m.store y) := by
  have rx : x.rank = 2 := let ⟨_, t, _⟩ := hx; t.rank
  have ry : y.rank = 2 := let ⟨_, t, _⟩ := hy; t.rank
  have plain : loadPair call (loadOperand prog n env) lit x y = (do
      let [v, w] ← loadFirst Operand.rank (loadOperand prog n env) [x, y] (stage := stageWith call) |
        stuck "two operands"
      pure (v, w)) := by
    obtain ⟨_, typed, _⟩ := hy
    cases typed <;> simp only [loadPair, Bool.and_false, Bool.false_eq_true, ite_false] <;> rfl
  rw [plain]
  simp only [loadFirst, List.all_cons, rx, ry, List.all_nil, BEq.rfl, Bool.and_self, ite_true, List.mapM_cons,
    List.mapM_nil, bind_assoc, pure_bind]
  exact (hx.read prog n env).bind ((hy.read prog n env).bind (ReadOnly.pure _ m))

/-- An operator other than `and` and `or` evaluates its operands, reads them
and applies to their values. -/
theorem evalExpr_binary {op : BinOp} (arith : op ≠ .and ∧ op ≠ .or) (prog : Program) (n : Nat) (env : Env)
    (a b : Expr) : ∃ lit, evalExpr prog (n + 1) env (.binary op a b) = nested 1 (do
      let x ← evalOperand prog n env a
      let y ← evalOperand prog n env b
      let (x, y) ← loadPair (loadGetter prog n env) (loadOperand prog n env) lit x y
      binary op x y fun _ => constantExpr (.binary op a b)) := by
  cases op <;> first | exact (arith.1 rfl).elim | exact (arith.2 rfl).elim | exact ⟨_, rfl⟩

/-- The order of an arithmetic or comparison operator: its left operand
is evaluated from the machine `m`; its right one from the machine the
left one leaves; both are read from the machine the right one leaves, and
the operator applies to the values read. -/
theorem binaryOrder {prog : Program} {env : Env} {op : BinOp} {a b : Expr} {n : Nat} {m : Machine}
    {Pa : Operand → Machine → Prop} {Pb : Operand → Operand → Machine → Prop}
    {post : Value → Machine → Prop} (arith : op ≠ .and ∧ op ≠ .or)
    (left : RunsAs (evalOperand prog n env a) m Pa)
    (right : ∀ oa s, Pa oa s → RunsAs (evalOperand prog n env b) s (Pb oa))
    (loads : ∀ oa s ob s', Pa oa s → Pb oa ob s' → Loads s'.store oa ∧ Loads s'.store ob)
    (finish : ∀ oa s ob s', Pa oa s → Pb oa ob s' → ∀ constant,
      RunsAs (binary op (operandValue s'.store oa) (operandValue s'.store ob) constant) s' post) :
    RunsAs (evalExpr prog (n + 1) env (.binary op a b)) m post := by
  have step (lit : Bool) : RunsAs (do
      let x ← evalOperand prog n env a
      let y ← evalOperand prog n env b
      let (x, y) ← loadPair (loadGetter prog n env) (loadOperand prog n env) lit x y
      binary op x y fun _ => constantExpr (.binary op a b)) m post := by
    apply left.bind
    intro oa s ha
    apply (right oa s ha).bind
    intro ob s' hb
    obtain ⟨la, lb⟩ := loads oa s ob s' ha hb
    exact (loadPair_loads la lb prog n env _ lit).bindRuns (finish oa s ob s' ha hb _)
  obtain ⟨lit, same⟩ := evalExpr_binary arith prog n env a b
  rw [same]
  exact (step lit).nested 1

/-- What `and` or `or` does once its left operand is read as the scalar
`v`, from the cell `r` when it is located: when the operand's truth
decides, it gives `v`, read again from its cell, and changes nothing;
otherwise it evaluates the right operand. -/
theorem logicTail {prog : Program} {env : Env} {s : Machine} {t : Ty} {v : Value} {isOr : Bool}
    {b : Expr} {n : Nat} {post : Value → Machine → Prop} (hv : ScalarValue t v) (r : Option Ref)
    (read : ∀ ref, r = some ref → ReadOnly (readRef ref) s v)
    (decided : truthOf v = some isOr → post v s)
    (right : truthOf v = some (!isOr) → RunsAs (evalExpr prog n env b) s post) :
    RunsAs (do
      let decides ← (do pure ((← asTruth v) == isOr))
      if decides then
        let w ← match r with
          | some ref => do
            let w ← readRef ref
            dropAll prog n env []
            pure w
          | none => do dropAll prog n env []; pure v
        dropAll prog n env []
        pure w
      else do
        dropAll prog n env []
        evalExpr prog n env b) s post := by
  have drop := dropEmptyRead prog n env s
  obtain ⟨c, truth⟩ : ∃ c, truthOf v = some c := by cases hv <;> exact ⟨_, rfl⟩
  have asTruth_v : asTruth v = pure c := by simp [asTruth, truth]
  rw [asTruth_v]
  simp only [pure_bind]
  split
  · rename_i same
    have eq : c = isOr := by simpa using same
    have finish : ReadOnly (do
        dropAll prog n env []
        dropAll prog n env []
        pure v) s v := drop.bind (drop.bind (ReadOnly.pure v s))
    have done := decided (eq ▸ truth)
    cases r with
    | none => exact finish.runs.weaken fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ done
    | some ref =>
      exact ((read ref rfl).bind finish).runs.weaken fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ done
  · rename_i differ
    have eq : c = !isOr := by cases c <;> cases isOr <;> simp_all
    exact drop.bindRuns (right (eq ▸ truth))

/-- The order of `and`, or of `or` when `isOr`: the left operand is
evaluated from the machine `m`, and read, with no change, from the
machine it leaves. When its truth decides, the operation gives it;
otherwise the right operand runs from that machine. -/
theorem logicOrder {prog : Program} {env : Env} {a b : Expr} {n : Nat} {m : Machine} {isOr : Bool}
    {Pa : Operand → Machine → Prop} {post : Value → Machine → Prop}
    (noCopy : copiedTest prog a = none)
    (left : RunsAs (evalOperand prog n env a) m Pa)
    (loads : ∀ oa s, Pa oa s → Loads s.store oa)
    (decided : ∀ oa s, Pa oa s → truthOf (operandValue s.store oa) = some isOr →
      post (operandValue s.store oa) s)
    (right : ∀ oa s, Pa oa s → truthOf (operandValue s.store oa) = some (!isOr) →
      RunsAs (evalExpr prog n env b) s post) :
    RunsAs (evalLogic prog (n + 1) env isOr a b [] []) m post := by
  rw [evalLogic]
  apply RunsAs.nested 2
  unfold logicWith
  rw [noCopy]
  apply left.bind
  intro oa s ha
  obtain ⟨t, typed, scalar⟩ := loads oa s ha
  have done := decided oa s ha
  have later := right oa s ha
  cases typed with
  | val type =>
    cases type.scalar scalar with
    | int => simp only [pure_bind]; exact logicTail (.int _) none (by simp) done later
    | intLit => simp only [pure_bind]; exact logicTail (.intLit _) none (by simp) done later
    | bool => simp only [pure_bind]; exact logicTail (.bool _) none (by simp) done later
  | loc slot part type =>
    have get := readPart (m := s) (r := ⟨_, _⟩) slot part type
    simp only [operandValue, slot, part, Option.bind_some, Option.getD_some] at done later
    cases type with
    | int => exact get.bindRuns (logicTail (.int _) (some _) (by rintro _ ⟨⟩; exact get) done later)
    | intLit => exact get.bindRuns (logicTail (.intLit _) (some _) (by rintro _ ⟨⟩; exact get) done later)
    | bool => exact get.bindRuns (logicTail (.bool _) (some _) (by rintro _ ⟨⟩; exact get) done later)

/-- An evaluated argument that a read gives, with no change, as
`pendingValue` says: a copy or a load of an operand that loads, a value,
or a cell passed by reference. -/
def PendingLoads (store : Array Value) : Pending → Prop
  | .copy o | .load o => Loads store o
  | .arg _ => True
  | _ => False

/-- An evaluated argument of a scalar parameter loads. -/
theorem PendingAt.loads {prog : Program} {env : Env} {store : Array Value} {prm : Param} {p : Pending}
    (h : PendingAt prog env store prm p) (scalar : prm.ty = .int ∨ prm.ty = .bool) : PendingLoads store p := by
  match p, h with
  | .copy _, h | .load _, h => exact ⟨_, h, scalar⟩
  | .arg (.value _), _ | .arg (.place _), _ => trivial
  | .arg (.temp _), ⟨_, _, ⟨S, ty⟩, _⟩ => rw [ty] at scalar; rcases scalar with h | h <;> cases h

/-- An evaluated argument of a scalar or a `read` struct parameter loads:
a struct parameter receives a temporary or a borrowed place. -/
theorem PendingAt.loadsTyped {prog : Program} {env : Env} {store : Array Value} {prm : Param} {p : Pending}
    (h : PendingAt prog env store prm p) (param : scalarParam prm = true ∨ structParam prog prm = true) :
    PendingLoads store p := by
  rcases param with param | param
  · exact h.loads (scalarParam_parts param).2
  · match p, h with
    | .arg _, _ => trivial
    | .copy _, h | .load _, h =>
      simp only [structParam, Bool.and_eq_true] at param
      have ty := param.2
      split at ty
      · rename_i S hS
        cases h with
        | val typed => rw [hS] at typed; rcases typed with ⟨-, h⟩ | h <;> cases h
        | loc _ _ typed => rw [hS] at typed; cases typed
      · cases ty

/-- Reading an evaluated argument that loads gives its value and changes
nothing. -/
theorem PendingLoads.read {m : Machine} {p : Pending} (h : PendingLoads m.store p) (prog : Program)
    (fuel : Nat) (env : Env) : ReadOnly (loadArg prog fuel env p) m (pendingValue m.store p) := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    match p, h with
    | .arg _, _ => exact (ReadOnly.pure _ m).nested 1
    | .copy o, ⟨t, typed, scalar⟩ =>
      have read := ((Loads.read ⟨t, typed, scalar⟩ prog n env).bind (f := fun v => pure (Arg.value v)) (ReadOnly.pure _ m)).nested 1
      cases typed <;> exact read
    | .load o, h =>
      exact ((Loads.read h prog n env).bind (ReadOnly.pure (Arg.value (operandValue m.store o)) m)).nested 1

/-- An evaluated argument that loads is read in one of the passes. -/
theorem PendingLoads.rank {store : Array Value} {p : Pending} (h : PendingLoads store p) :
    1 ≤ p.rank ∧ p.rank ≤ 3 := by
  match p, h with
  | .arg _, _ => simp [Pending.rank]
  | .copy _, ⟨_, typed, _⟩ => cases typed <;> simp [Pending.rank, Operand.copyRank, Operand.rank]
  | .load _, ⟨_, typed, _⟩ => simp [Pending.rank, typed.rank]

/-- Reading evaluated arguments that load gives their values, and changes
nothing: the order of the reads does not show. -/
theorem loadArgs_loads {m : Machine} {ps : List Pending} (each : ∀ p ∈ ps, PendingLoads m.store p)
    (prog : Program) (fuel : Nat) (env : Env) :
    ReadOnly (loadArgs prog fuel env ps) m (ps.map (pendingValue m.store)) := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    rw [loadArgs]
    refine ReadOnly.nested 1 ?_
    have read := fun p mem => (each p mem).read prog n env
    have ranks := fun p mem => (each p mem).rank
    unfold loadPending
    dsimp only
    split
    · refine loadOrRelease_read Pending.rank _ _ _ _ ps m _ read ranks fun p mem => ?_
      match p, each p mem with
      | .arg _, _ | .copy _, _ => rfl
      | .load _, ⟨_, typed, _⟩ => cases typed <;> rfl
    · refine loadFirst_staged Pending.rank _ _ ps m _ read ranks fun p mem => ?_
      match p, each p mem with
      | .arg _, _ | .copy _, _ => rfl
      | .load _, ⟨_, typed, _⟩ => cases typed <;> rfl

/-- What a call does once its function returns, when no place of its own dies
with it: it destroys its result when it is a statement, then the temporaries
it made for its evaluated arguments `ps`, the last made first. -/
def callEnd (prog : Program) (fuel : Nat) (env : Env) (discard : Bool) (ps : List Pending) :
    Result → List Arg → EvalM Unit :=
  fun r => finishCall (destroy prog fuel) (dropAll prog fuel env) [] [] discard ⟨[], []⟩ [] 0 ps (pure r.owned)

/-- The order of a call of the function `fd`: its arguments are
evaluated, left to right, from the machine `m`; they are read, with no
change, from the machine the last one leaves; and the function runs from
that machine, on the values read. A call that is a statement gives
nothing, unless it may raise (`diesFirst`). -/
theorem callOrder {prog : Program} {env : Env} {f : Name} {fd : FunDecl} {args : List Expr}
    {discard : Bool} {n : Nat} {m : Machine} {Pargs : List Pending → Machine → Prop}
    {Q : Result → Machine → Prop} {post : Result → Machine → Prop} (ordinary : Check.OrdinaryCallee f)
    (struct : findStruct prog f = none) (found : findCallee prog f = some fd)
    (noOut : ∀ p ∈ fd.params, p.conv ≠ .out) (noOrigin : fd.origin = none)
    (argsRun : RunsAs (evalArgs prog n env fd.params args [] f) m Pargs)
    (loads : ∀ ps s, Pargs ps s → ∀ p ∈ ps, PendingLoads s.store p)
    (call : ∀ ps s raised, Pargs ps s →
      RunsAs (callFun prog n fd (ps.map (pendingValue s.store)) (callEnd prog n env (discard && diesFirst prog env (.call f args)) ps) raised) s Q)
    (finish : ∀ r s, Q r s → post (if discard && diesFirst prog env (.call f args) && r matches .value _ then .value .none else r) s) :
    RunsAs (evalCall prog (n + 1) env (.call f args) [] [] [] discard) m post := by
  have same : fd.params.filter (fun p => p.conv != .out) = fd.params := by
    rw [List.filter_eq_self]
    intro p mem
    simp [noOut p mem]
  have turns : calleeTurns f = ([], f) := by simp [calleeTurns, ordinary.turns]
  have operands : operandTurns f = [] := by simp [operandTurns, reflectedCallee, ordinary.noMethod, turns]
  have temps : callTemps (.call f args) [] = ⟨[], []⟩ := rfl
  have lateNone (backs : Bool) : lateDrops backs [] = ([], []) := by cases backs <;> rfl
  rw [evalCall]
  simp only [temps, List.filter_nil, lateNone, callEnds, turns, ordinary.struct, struct, found, callParams, Interp.inPlace,
    noOrigin, same, operands, callTurned, turnsAfter, List.isEmpty_nil, ite_true]
  apply RunsAs.nested 1
  apply argsRun.bind
  intro ps s hps
  have each := loads ps s hps
  apply (loadArgs_loads each prog n env).bindRuns
  apply (dropEmptyRead prog n env s).bindRuns
  apply (call ps s _ hps).bind
  intro r s' hq
  exact (dropEmptyRead prog n env s').bindRuns (RunsAs.pure (finish r s' hq))

end MojoGrimoire.Soundness
