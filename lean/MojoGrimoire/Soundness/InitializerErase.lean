import MojoGrimoire.Soundness.InitializerFrame
import MojoGrimoire.Soundness.RefPlaces

/-!
Removing the binding of the receiver changes no step of a scalar expression
that uses only ordinary variables and calls ordinary functions. The result is
an equality of actions, so the machine, including the receiver's cell, is
left in place on both sides. Delayed reads need a separate argument: the
operand and pending argument forms that can still consult the environment
(a late getter, a move or a literal) never arise.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

inductive ReceiverFree (prog : Program) : Expr → Prop where
  | int (n : Int) : ReceiverFree prog (.int n)
  | bool (b : Bool) : ReceiverFree prog (.bool b)
  | var {x} (other : x ≠ "self") : ReceiverFree prog (.place (.var x))
  | unary {op a} (arg : ReceiverFree prog a) : ReceiverFree prog (.unary op a)
  | binary {op a b} (left : ReceiverFree prog a) (right : ReceiverFree prog b) :
      ReceiverFree prog (.binary op a b)
  | call {f fd args} (other : f ≠ "self") (callee : ScalarCallee prog f fd)
      (ordinary : ∀ p ∈ fd.params, scalarParam p = true) (each : ∀ a ∈ args, ReceiverFree prog a) :
      ReceiverFree prog (.call f args)

namespace ReceiverFree

variable {prog : Program} {e : Expr} {env rest : Env}

theorem scalar (h : ReceiverFree prog e) : scalarExpr e = true := by
  induction h with
  | int | bool | var => rfl
  | unary _ ih => exact ih
  | binary _ _ l r => simp [scalarExpr, l, r]
  | call _ _ _ _ ih => simpa only [scalarExpr, scalarArgs_eq_all, List.all_eq_true] using ih

/-- Two actions coincide, and any successful result satisfies the given
restriction on its shape. -/
structure Same {α : Type} (x y : EvalM α) (P : α → Prop) : Prop where
  eq : x = y
  gives : ∀ {m s a}, x.run m = (.ok a, s) → P a

variable {α β : Type} {x y : EvalM α} {P : α → Prop} {Q : β → Prop}
  {f g : α → EvalM β}

theorem Same.bindEq (first : Same x y P) (next : ∀ a, P a → f a = g a) :
    (x >>= f) = (y >>= g) := by
  rw [← first.eq]
  change ((x >>= f).run : Machine → _) = (x >>= g).run
  funext m
  rw [runReadBind, runReadBind]
  generalize h : x.run m = res
  obtain ⟨r, s⟩ := res
  cases r with
  | error => rfl
  | ok a => simp only [next a (first.gives h)]

theorem Same.bind (first : Same x y P) (next : ∀ a, P a → Same (f a) (g a) Q) :
    Same (x >>= f) (y >>= g) Q := by
  refine ⟨first.bindEq fun a ha => (next a ha).eq, fun ok => ?_⟩
  obtain ⟨a, _, ran, last⟩ := runBind_ok ok
  exact (next a (first.gives ran)).gives last

theorem Same.nested (d : Nat) (h : Same x y P) : Same (nested d x) (nested d y) P := by
  refine ⟨congrArg (Interp.nested d) h.eq, fun ok => ?_⟩
  obtain ⟨_, _, inner⟩ := runNested_ok ok
  exact h.gives inner

theorem Same.any (eq : x = y) : Same x y (fun _ => True) :=
  ⟨eq, fun _ => trivial⟩

theorem Same.pure {a : α} (ha : P a) : Same (pure a) (pure a) P :=
  ⟨rfl, fun ok => by cases ok; exact ha⟩

theorem Same.out : Same (fail .outOfFuel) (fail .outOfFuel) P :=
  ⟨rfl, fun ok => by cases ok⟩

def Simple : Operand → Prop
  | .loc _ | .val _ => True
  | _ => False

def Ready : Pending → Prop
  | .arg _ => True
  | .load o | .copy o => Simple o
  | _ => False

theorem Simple.load {o : Operand} (h : Simple o) (prog : Program) (n : Nat) (env rest : Env) :
    loadOperand prog n env o = loadOperand prog n rest o := by
  cases n with
  | zero => rfl
  | succ => cases o <;> first | rfl | exact h.elim

theorem Ready.load {p : Pending} (h : Ready p) (prog : Program) (n : Nat) (env rest : Env) :
    loadArg prog n env p = loadArg prog n rest p := by
  cases n with
  | zero => rfl
  | succ k =>
    match p, h with
    | .arg _, _ => rfl
    | .load o, h | .copy o, h => simp only [loadArg, Simple.load h prog k env rest]

theorem loopEq {xs : List α} {init : β} {f g : α → β → EvalM (ForInStep β)}
    (each : ∀ a ∈ xs, ∀ b, f a b = g a b) :
    forIn xs init f = forIn xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons, List.forIn_cons, each a (.head _)]
    simp only [ih (each := fun b hb => each b (.tail _ hb))]

theorem loadsEq {xs : List α} {load other : α → EvalM β} (rank : α → Nat)
    (each : ∀ a ∈ xs, load a = other a) :
    loadFirst rank load xs = loadFirst rank other xs := by
  unfold loadFirst
  split
  · rename_i allTwo
    clear allTwo
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.mapM_cons, List.mapM_cons, each a (.head _), ih (fun b hb => each b (.tail _ hb))]
  · dsimp only
    apply Same.bindEq (P := fun _ => True) _ (fun _ _ => rfl)
    apply Same.any
    apply loopEq
    intro r _ out
    apply Same.bindEq (P := fun _ => True) _ (fun _ _ => rfl)
    apply Same.any
    apply loopEq
    rintro ⟨a, i⟩ mem state
    dsimp only
    rw [each a (List.fst_mem_of_mem_zipIdx mem)]

theorem emptyDrops (prog : Program) (n : Nat) (env rest : Env) :
    dropAll prog n env [] = dropAll prog n rest [] := by
  cases n <;> rfl

theorem dropsEq {ms : List Made} {f g : Made → EvalM Unit}
    (each : ∀ m ∈ ms, f m = g m) : forM ms f = forM ms g := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.forM_cons, List.forM_cons, each m (.head _), ih (fun a ha => each a (.tail _ ha))]

theorem cleanup {ps : List Pending} (each : ∀ p ∈ ps, Ready p) (prog : Program) (n : Nat)
    (env rest : Env) (args : List Arg) :
    dropMade (destroy prog n) (dropAll prog n env [·]) args (madeBy 0 [] ps) =
      dropMade (destroy prog n) (dropAll prog n rest [·]) args (madeBy 0 [] ps) := by
  have plain : ∀ p ∈ ps, NoPendingTemp p := by
    intro p mem o x
    have := each p mem
    constructor <;> rintro rfl <;> exact this
  have onlyArgs := (madeBy_temps plain).1
  generalize madeBy 0 [] ps = made at onlyArgs ⊢
  cases args <;> cases made <;> simp only [dropMade]
  all_goals
    apply Same.bindEq (Same.any rfl)
    intro _ _
    apply dropsEq
    intro m hm
    obtain ⟨i, _, rfl, _⟩ := onlyArgs m (List.mem_reverse.mp hm)
    rfl

structure Stable (prog : Program) (env rest : Env) (e : Expr) : Prop where
  shape : ReceiverFree prog e
  place : ∀ p, e = .place p → ∀ n, placeRef prog n env p = placeRef prog n rest p
  value : ∀ n, evalExpr prog n env e = evalExpr prog n rest e
  result : ∀ n, evalResult prog n env e = evalResult prog n rest e

theorem now (h : ReceiverFree prog e) : Interp.lateCall prog e = none ∧ copiedTest prog e = none := by
  cases h with
  | call _ callee => exact ⟨lateCall_free callee.free _, copiedTest_free callee.free _⟩
  | _ => exact ⟨rfl, rfl⟩

theorem Stable.operand (h : Stable prog env rest e) (n : Nat) :
    Same (evalOperand prog n env e) (evalOperand prog n rest e) Simple := by
  cases n with
  | zero => exact Same.out
  | succ k =>
    by_cases place : ∃ p, e = .place p
    · obtain ⟨p, rfl⟩ := place
      exact Same.nested 1 ((Same.any (h.place p rfl k)).bind fun _ _ => Same.pure trivial)
    have direct (scope : Env) := operandNow (env := scope) k (fun p hp => place ⟨p, hp⟩)
      (by intros; intro eq; subst e; cases h.shape) (by intros; intro eq; subst e; cases h.shape)
      (by intros; intro eq; subst e; cases h.shape) (by intros; intro eq; subst e; cases h.shape) h.shape.now.1
    rw [direct, direct]
    exact Same.nested 1 ((Same.any (h.result k)).bind fun r _ =>
      Same.pure (by cases r <;> trivial))

theorem Stable.prepare (h : Stable prog env rest e) (n : Nat) (p : Param)
    (param : scalarParam p = true) :
    Same (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) p e)
      (prepareArg prog (placeRef prog n rest) (evalOperand prog n rest) (evalResult prog n rest ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k rest a) p e) Ready := by
  have copied : Same (do pure (Pending.copy (← evalOperand prog n env e)))
      (do pure (Pending.copy (← evalOperand prog n rest e))) Ready :=
    (h.operand n).bind fun _ ho => Same.pure ho
  have loaded : Same (do pure (Pending.load (← evalOperand prog n env e)))
      (do pure (Pending.load (← evalOperand prog n rest e))) Ready :=
    (h.operand n).bind fun _ ho => Same.pure ho
  have result (k : Nat) := Same.any (h.result k)
  have late := h.shape.now.1
  unfold prepareArg
  rcases (scalarParam_parts param).1 with conv | conv | conv <;> rw [conv]
  · have byValue := passedByValue_byValue (prog := prog) param (by simp [conv])
    cases h.shape
    case var => simpa only [byValue, ite_true] using loaded
    all_goals
      simp only [byValue, late, ite_true]
      exact (result n).bind fun r _ => by cases r <;> exact Same.pure trivial
  · cases h.shape
    case var => exact copied
    all_goals
      simp only [late, Option.isSome_none, Bool.false_eq_true, ite_false]
      cases n with
      | zero => exact Same.out.bind fun _ h => False.elim h
      | succ k => exact (result k).bind fun r _ => Same.pure (by cases r <;> trivial)
  · have byValue := passedByValue_scalar (prog := prog) param
    rw [conv] at byValue
    cases h.shape
    case var =>
      simp only [byValue]
      exact (Same.any (h.place _ rfl n)).bind fun _ _ => Same.pure trivial
    all_goals
      simp only [byValue, late]
      apply (result n).bind
      rintro (_ | _) _
      · exact (Same.any rfl).bind fun _ _ => Same.pure trivial
      · exact Same.pure trivial

theorem arguments (n : Nat) (params : List Param) (args : List Expr) (acc : List Pending)
    (ordinary : ∀ p ∈ params, scalarParam p = true)
    (each : ∀ a ∈ args, Stable prog env rest a) (ready : ∀ p ∈ acc, Ready p) :
    Same (evalArgs prog n env params args acc) (evalArgs prog n rest params args acc)
      (fun ps => ∀ p ∈ ps, Ready p) := by
  induction n generalizing params args acc with
  | zero => exact Same.out
  | succ k ih =>
    have done := fun p hp => ready p (List.mem_reverse.mp hp)
    cases params with
    | nil => exact Same.nested 1 (Same.pure done)
    | cons p params =>
      cases args with
      | nil => exact Same.nested 1 (Same.pure done)
      | cons a args =>
        have first := each a (.head _)
        have unindexed (scope : Env) : intElemArg prog scope p a = pure := by
          funext arg
          exact intElemArg_eq_pure prog scope p a arg (by rintro _ rfl; cases first.shape; rfl)
        rw [evalArgs, evalArgs]
        simp only [unindexed, bind_pure]
        apply (Same.nested 1 (first.prepare k p (ordinary p (.head _)))).bind
        intro q hq
        apply ih _ _ _ (fun b hb => ordinary b (.tail _ hb)) (fun b hb => each b (.tail _ hb))
        intro b hb
        rcases List.mem_cons.mp hb with rfl | mem
        · exact hq
        · exact ready b mem

theorem callEq {f : Name} {fd : FunDecl} {args : List Expr} (callee : ScalarCallee prog f fd)
    (ordinary : ∀ p ∈ fd.params, scalarParam p = true) (each : ∀ a ∈ args, Stable prog env rest a)
    (n : Nat) (discard : Bool) :
    evalCall prog n env (.call f args) [] [] [] discard =
      evalCall prog n rest (.call f args) [] [] [] discard := by
  cases n with
  | zero => rfl
  | succ k =>
    have same : fd.params.filter (fun p => p.conv != .out) = fd.params := by
      rw [List.filter_eq_self]
      intro p mem
      simp [callee.noOut p mem]
    simp only [evalCall, findStruct_free callee.free, callee.found, List.isEmpty_nil, ite_true,
      List.filter_nil, callParams, inPlace, callee.origin, same, emptyDrops prog k env rest]
    apply congrArg (Interp.nested 1)
    apply Same.bindEq (arguments k _ _ [] ordinary each (by simp))
    intro ps ready
    have load : loadArgs prog k env ps = loadArgs prog k rest ps := by
      cases k with
      | zero => rfl
      | succ j =>
        exact congrArg (Interp.nested 1) (loadsEq Pending.rank fun p hp =>
          (ready p hp).load prog j env rest)
    simp only [load, cleanup ready prog k env rest]

theorem logicEq {a b : Expr} (left : Stable prog env rest a) (right : Stable prog env rest b)
    (n : Nat) (isOr : Bool) :
    evalLogic prog n env isOr a b [] [] = evalLogic prog n rest isOr a b [] [] := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [evalLogic, evalLogic]
    apply congrArg (Interp.nested 2)
    unfold logicWith
    rw [left.shape.now.2]
    apply (left.operand k).bindEq
    intro o ho
    simp only [List.filter_nil, emptyDrops prog k env rest, right.value k]
    cases o with
    | val v => cases v <;> rfl
    | _ => first | rfl | exact ho.elim

theorem binaryEq {a b : Expr} (left : Stable prog env rest a) (right : Stable prog env rest b)
    (n : Nat) (op : BinOp) :
    evalExpr prog n env (.binary op a b) = evalExpr prog n rest (.binary op a b) := by
  cases n with
  | zero => rfl
  | succ k =>
    let step (scope : Env) : EvalM Value := do
      let os := [← evalOperand prog k scope a, ← evalOperand prog k scope b]
      let [x, y] ← loadFirst Operand.rank (loadOperand prog k scope) os | stuck "two operands"
      Interp.binary op x y
    have eq : step env = step rest := by
      apply (left.operand k).bindEq
      intro x hx
      apply (right.operand k).bindEq
      intro y hy
      have load : loadFirst Operand.rank (loadOperand prog k env) [x, y] =
          loadFirst Operand.rank (loadOperand prog k rest) [x, y] := by
        apply loadsEq
        intro o mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact hx.load prog k env rest
        · exact hy.load prog k env rest
      simp only [load]
    have arith := congrArg (Interp.nested 1) eq
    cases op with
    | and => exact congrArg (Interp.nested 1) (logicEq left right k false)
    | or => exact congrArg (Interp.nested 1) (logicEq left right k true)
    | _ => exact arith

theorem Stable.direct (h : ReceiverFree prog e)
    (place : ∀ p, e = .place p → ∀ n, placeRef prog n env p = placeRef prog n rest p)
    (direct : ∀ f args, e ≠ .call f args)
    (value : ∀ n, evalExpr prog n env e = evalExpr prog n rest e) :
    Stable prog env rest e := by
  refine ⟨h, place, value, fun n => ?_⟩
  cases n with
  | zero => rfl
  | succ k =>
    cases h with
    | call => exact absurd rfl (direct _ _)
    | _ => simp only [evalResult, explicitBuiltinCopy, value k]

theorem stable (h : ReceiverFree prog e) (name : Name) (loc : Nat) (rest : Env) :
    Stable prog (receiverEnv name loc rest) rest e := by
  induction h with
  | int n => exact .direct (.int n) (by simp) (by simp) fun k => by cases k <;> rfl
  | bool b => exact .direct (.bool b) (by simp) (by simp) fun k => by cases k <;> rfl
  | @var x other =>
    have place (k : Nat) : placeRef prog k (receiverEnv name loc rest) (.var x) =
        placeRef prog k rest (.var x) := by
      cases k <;> simp only [placeRef, receiverEnv, lookupVar, lookup_cons_ne other]
    refine .direct (.var other) (by rintro _ ⟨⟩; exact place) (by simp) ?_
    intro k
    cases k <;> simp only [evalExpr, explicitBuiltinCopy, place]
  | @unary op a arg ih =>
    refine .direct (.unary arg) (by simp) (by simp) ?_
    intro k
    cases k with
    | zero => rfl
    | succ j =>
      cases op <;> simp only [evalExpr, explicitBuiltinCopy, ih.value j, ih.result j]
  | binary left right l r =>
    exact .direct (.binary left right) (by simp) (by simp) fun k => binaryEq l r k _
  | @call f fd args other callee ordinary each ih =>
    have result (k : Nat) : evalResult prog k (receiverEnv name loc rest) (.call f args) =
        evalResult prog k rest (.call f args) := by
      cases k with
      | zero => rfl
      | succ j => exact congrArg (Interp.nested 1) (callEq callee ordinary ih j false)
    refine ⟨.call other callee ordinary each, by simp, fun k => ?_, result⟩
    cases k <;> simp only [evalExpr, explicitBuiltinCopy, result]

/-- Removal of the receiver binding preserves the entire run, including
the effects of calls on mutable parameters. -/
theorem erase (h : ReceiverFree prog e) (n : Nat) (name : Name) (loc : Nat) (rest : Env) :
    evalExpr prog n (receiverEnv name loc rest) e = evalExpr prog n rest e :=
  (h.stable name loc rest).value n

end ReceiverFree
end MojoGrimoire.Soundness
