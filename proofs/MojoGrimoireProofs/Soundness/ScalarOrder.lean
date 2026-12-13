import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.LoadFirst
import MojoGrimoireProofs.Soundness.ScalarArgs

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
`print` evaluates its arguments left to right, each from the machine the
one before it leaves, reads them all from the machine the last one
leaves, and writes its line there, after every line its arguments wrote.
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

/-- An operand that is no place, literal or transfer, and reads no getter
late, is evaluated at once, the calls in it with their effects, and gives
what it evaluates to. -/
theorem operandNow {prog : Program} {env : Env} {e : Expr} (n : Nat) (notPlace : ∀ p, e ≠ .place p)
    (notList : ∀ t es, e ≠ .list t es) (notTransfer : ∀ p, e ≠ .transfer p)
    (notDropsList : ∀ t es pre early post, e ≠ .withDrops (.list t es) pre early post)
    (notTemp : ∀ x v, e ≠ .temp x v)
    (late : Interp.lateCall prog e = none) :
    evalOperand prog (n + 1) env e = nested 1 (do pure (Operand.ofResult (← evalResult prog n env e))) := by
  cases e
  case place p => exact absurd rfl (notPlace p)
  case list t es => exact absurd rfl (notList t es)
  case transfer p => exact absurd rfl (notTransfer p)
  case withDrops inner pre early post =>
    cases inner with
    | list t es => exact absurd rfl (notDropsList t es pre early post)
    | _ => simp only [evalOperand, late]
  case temp x v => exact absurd rfl (notTemp x v)
  all_goals simp only [evalOperand, late]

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
    (finish : ∀ oa s ob s', Pa oa s → Pb oa ob s' →
      RunsAs (binary op (operandValue s'.store oa) (operandValue s'.store ob)) s' post) :
    RunsAs (evalExpr prog (n + 1) env (.binary op a b)) m post := by
  have step : RunsAs (do
      let os := [← evalOperand prog n env a, ← evalOperand prog n env b]
      let [x, y] ← loadFirst Operand.rank (loadOperand prog n env) os | stuck "two operands"
      binary op x y) m post := by
    apply left.bind
    intro oa s ha
    apply (right oa s ha).bind
    intro ob s' hb
    obtain ⟨la, lb⟩ := loads oa s ob s' ha hb
    have ra : oa.rank = 2 := let ⟨_, t, _⟩ := la; t.rank
    have rb : ob.rank = 2 := let ⟨_, t, _⟩ := lb; t.rank
    simp only [loadFirst, List.all_cons, ra, rb, List.all_nil, BEq.rfl, Bool.and_self, ite_true,
      List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
    exact (la.read prog n env).bindRuns ((lb.read prog n env).bindRuns (finish oa s ob s' ha hb))
  cases op <;> first | exact step.nested 1 | exact (arith.1 rfl).elim | exact (arith.2 rfl).elim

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
      let decides := (← asTruth v) == isOr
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
  | .arg (.value _), _ | .arg (.place _), _ | .arg (.tempBack _ _), _ => trivial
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
    | .copy o, h | .load o, h =>
      exact ((Loads.read h prog n env).bind (ReadOnly.pure (Arg.value (operandValue m.store o)) m)).nested 1

/-- An evaluated argument that loads is read in one of the passes. -/
theorem PendingLoads.rank {store : Array Value} {p : Pending} (h : PendingLoads store p) :
    p.rank ≤ 3 := by
  match p, h with
  | .arg _, _ => simp [Pending.rank]
  | .copy _, _ => simp only [Pending.rank]; split <;> (try split) <;> omega
  | .load _, ⟨_, typed, _⟩ => simp [Pending.rank, typed.rank]

/-- Reading evaluated arguments that load gives their values, and changes
nothing: the order of the reads does not show. -/
theorem loadArgs_loads {m : Machine} {ps : List Pending} (each : ∀ p ∈ ps, PendingLoads m.store p)
    (prog : Program) (fuel : Nat) (env : Env) :
    ReadOnly (loadArgs prog fuel env ps) m (ps.map (pendingValue m.store)) := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    exact (loadFirst_read Pending.rank (loadArg prog n env) _ ps m (fun p mem => (each p mem).read prog n env)
      (fun p mem => (each p mem).rank)).nested 1

/-- What a call does once its function returns: it destroys its result
when it is a statement, then the temporaries it made for its evaluated
arguments `ps`, the last made first. -/
def callEnd (prog : Program) (fuel : Nat) (env : Env) (discard : Bool) (ps : List Pending) :
    Result → List Arg → EvalM Unit :=
  fun r as => do
    dropAll prog fuel env []
    if discard then destroy prog fuel r.owned
    dropMade (destroy prog fuel) (dropAll prog fuel env [·]) as (madeBy 0 [] ps)

/-- The order of a call of the function `fd`: its arguments are
evaluated, left to right, from the machine `m`; they are read, with no
change, from the machine the last one leaves; and the function runs from
that machine, on the values read. A call that is a statement gives
nothing. -/
theorem callOrder {prog : Program} {env : Env} {f : Name} {fd : FunDecl} {args : List Expr}
    {discard : Bool} {n : Nat} {m : Machine} {Pargs : List Pending → Machine → Prop}
    {Q : Result → Machine → Prop} {post : Result → Machine → Prop}
    (struct : findStruct prog f = none) (found : findCallee prog f = some fd)
    (noOut : ∀ p ∈ fd.params, p.conv ≠ .out) (noOrigin : fd.origin = none)
    (argsRun : RunsAs (evalArgs prog n env fd.params args) m Pargs)
    (loads : ∀ ps s, Pargs ps s → ∀ p ∈ ps, PendingLoads s.store p)
    (call : ∀ ps s, Pargs ps s →
      RunsAs (callFun prog n fd (ps.map (pendingValue s.store)) (callEnd prog n env discard ps)) s Q)
    (finish : ∀ r s, Q r s → post (if discard && r matches .value _ then .value .none else r) s) :
    RunsAs (evalCall prog (n + 1) env (.call f args) [] [] [] discard) m post := by
  rw [evalCall]
  have same : fd.params.filter (fun p => p.conv != .out) = fd.params := by
    rw [List.filter_eq_self]
    intro p mem
    simp [noOut p mem]
  simp only [struct, found, List.isEmpty_nil, ite_true, List.filter_nil, callParams, inPlace, noOrigin, same]
  apply RunsAs.nested 1
  apply argsRun.bind
  intro ps s hps
  have each := loads ps s hps
  apply (loadArgs_loads each prog n env).bindRuns
  apply (dropEmptyRead prog n env s).bindRuns
  apply (call ps s hps).bind
  intro r s' hq
  exact (dropEmptyRead prog n env s').bindRuns (RunsAs.pure (finish r s' hq))

/-- One argument of `print`, evaluated by `operand`: a string literal is
kept as it is, and any other expression is evaluated into an operand,
not read. -/
def printPart (operand : Expr → EvalM Operand) : Expr → EvalM (Sum String Operand)
  | .str t => pure (.inl t)
  | a => do pure (.inr (← operand a))

/-- An argument of `print` that is no string literal is evaluated into an
operand. -/
theorem printPart_operand (operand : Expr → EvalM Operand) {a : Expr} (notStr : ∀ t, a ≠ .str t) :
    printPart operand a = (do pure (.inr (← operand a))) := by
  cases a <;> first | exact absurd rfl (notStr _) | rfl

/-- An evaluated argument of `print` that a read gives, with no change: a
string literal, or an operand of some type. -/
def PartLoads (store : Array Value) : Sum String Operand → Prop
  | .inl _ => True
  | .inr o => ∃ t, OperandAt store t o

/-- The text that `print` writes of an evaluated argument, read from
`store`. -/
def partText (store : Array Value) : Sum String Operand → String
  | .inl t => t
  | .inr o => (operandValue store o).narrow.show

/-- The order of `print`'s arguments: the first is evaluated, without
being read, from the machine `m`, and the others, left to right, from
the machine it leaves. -/
theorem partsOrder {operand : Expr → EvalM Operand} {a : Expr} {rest : List Expr} {m : Machine}
    {P : Sum String Operand → Machine → Prop} {post : List (Sum String Operand) → Machine → Prop}
    (first : RunsAs (printPart operand a) m P)
    (later : ∀ x s, P x s → RunsAs (rest.mapM (printPart operand)) s fun xs => post (x :: xs)) :
    RunsAs ((a :: rest).mapM (printPart operand)) m post := by
  rw [List.mapM_cons]
  exact first.bind fun x s h => (later x s h).bind fun _ _ h' => RunsAs.pure h'

/-- Once every argument of `print` is evaluated, the evaluated arguments
are given in order, and nothing changes. -/
theorem partsDone {operand : Expr → EvalM Operand} {m : Machine}
    {post : List (Sum String Operand) → Machine → Prop} (h : post [] m) :
    RunsAs (([] : List Expr).mapM (printPart operand)) m post :=
  RunsAs.pure h

/-- The order of `print`: its arguments are evaluated, left to right,
from the machine `m`, in the order of `print`'s arguments; every one is
read, with no change, from the machine the last one leaves; and the line
of the texts read is written there, after every line the arguments
wrote. -/
theorem printOrder {prog : Program} {env : Env} {args : List Expr} {refs : Bool} {n : Nat}
    {m : Machine} {P : List (Sum String Operand) → Machine → Prop} {post : Env → Machine → Prop}
    (parts : RunsAs (args.mapM (printPart (evalOperand prog n env))) m P)
    (loads : ∀ os s, P os s → ∀ part ∈ os, PartLoads s.store part)
    (finish : ∀ os s, P os s →
      post env {s with output := s.output.push (" ".intercalate (os.map (partText s.store)))}) :
    RunsAs (execStmt prog (n + 1) refs env (.print args)) m post := by
  apply RunsAs.nested 1
  refine RunsAs.bind (q := fun _ s => post env s) ?_ fun _ _ h => RunsAs.pure h
  unfold printLine
  refine parts.bind fun os s h => ?_
  have each := loads os s h
  refine (loadFirst_read _ _ (partText s.store) os s (fun part mem => ?_) (fun part mem => ?_)).bindRuns
    fun _ => ⟨rfl, finish os s h⟩
  · match part, each part mem with
    | .inl _, _ => exact ReadOnly.pure _ s
    | .inr _, ⟨_, typed⟩ => exact (typed.loadExact prog n env).bind (ReadOnly.pure _ s)
  · match part, each part mem with
    | .inl _, _ => simp
    | .inr _, ⟨_, typed⟩ => simp [typed.rank]

end MojoGrimoire.Soundness
