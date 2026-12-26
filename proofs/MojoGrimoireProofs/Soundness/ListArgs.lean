import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.ScalarCallValue

/-!
The arguments of the methods of a list, `append` and `pop`, and the
method's own step on the list's elements, for elements that hold no
storage. `Soundness/ListMethodFrame.lean` runs the whole call.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- `append` and `pop` run as `listMethodOn` runs them: the methods that
take elements out to destroy them are others. -/
theorem listMethodRun_plain (equal : Bool → Ty → Side → Side → EvalM Bool) (drop : Value → EvalM Unit)
    (copy : Value → EvalM Value) (fuel : Nat) (elem : Ty) {loc cap : Nat} {es : Storage Value} {m : Machine}
    {name : Name} (vs : List Value) (sides : List Side) {post : Result → Array Value → Prop}
    (plain : name = "append" ∧ (∃ v, vs = [v]) ∨ name = "pop" ∧ (vs = [] ∨ ∃ v, vs = [v]))
    (slot : m.store[loc]? = some (.list es cap))
    (run : Executes (listMethodOn ⟨loc, []⟩ es cap name vs) m post) :
    Executes (listMethodRun equal drop copy fuel elem ⟨loc, []⟩ name vs sides) m post := by
  unfold listMethodRun
  apply (readListRoot slot).bindExec
  rcases plain with ⟨rfl, v, rfl⟩ | ⟨rfl, rfl | ⟨v, rfl⟩⟩ <;> exact run

/-- One argument of a list method is evaluated, then read. -/
theorem listArg_runs {env : Env} {m : Machine} {u : Ty} (a : Expr)
    (prepare : Expr → EvalM (Expr × Operand)) (rank : Expr × Operand → Nat)
    (read : Expr × Operand → EvalM (Side × Option Value))
    (run : Executes (prepare a) m (fun o store => o.1 = a ∧ OperandAt store u o.2 ∧ Overwrites env m.store store))
    (ranks : ∀ o store, OperandAt store u o → rank (a, o) = 2)
    (reads : ∀ o (s : Machine), OperandAt s.store u o → ReadOnly (read (a, o)) s ((none, operandValue s.store o), none)) :
    Executes (do
        let ss ← loadFirst rank read (← [a].mapM prepare)
        pure (ss.map (·.1), ss.filterMap (·.2))) m
      (fun r store => r.2 = [] ∧ (∃ o, OperandAt store u o ∧ r.1.map (·.2) = [operandValue store o]) ∧
        Overwrites env m.store store) := by
  simp only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc]
  refine run.bind ?_
  rintro ⟨_, o⟩ s ⟨rfl, held, grown⟩
  apply (loadFirst_read rank read (fun _ => ((none, operandValue s.store o), none)) [(_, o)] s
    (by rintro x mem; cases List.mem_singleton.mp mem; exact reads o s held)
    (by rintro x mem; cases List.mem_singleton.mp mem; simp [ranks o _ held])).bindExec
  exact Executes.pure ⟨rfl, ⟨o, held, rfl⟩, grown⟩

/-- What the argument list of a list method of the fragment is: none, or
one scalar. -/
def ListArgs (prog : Program) (n : Nat) (env : Env) (m : Machine) (Arg : List Value → Prop) (args : List Expr) : Prop :=
  args = [] ∧ Arg [] ∨ ∃ a u, args = [a] ∧ NoLiteral a ∧ (∀ w, ScalarValue u w → Arg [w]) ∧
    (u = .int ∨ u = .bool) ∧
    Executes (evalOperand prog n env a) m (fun o store => OperandAt store u o ∧ Overwrites env m.store store)

/-- The arguments of `append` and `pop` are evaluated and read before the
method runs, and leave no temporary to destroy. -/
theorem listArgs_plain {prog : Program} {fuel : Nat} {env : Env} {m : Machine}
    (get : FunDecl → List Pending → (pre early post : List Place) → EvalM Result)
    (drop : Value → EvalM Unit) (ev : Evaluators) (k : Nat)
    {name : Name} {args : List Expr} {Arg : List Value → Prop}
    (plain : name = "append" ∨ name = "pop") (arg : ListArgs prog fuel env m Arg args) :
    Executes (listArgs (evalOperand prog fuel env) (loadResult (loadOperand prog fuel env) get) drop
        (copied prog k ev) false name args) m
      (fun r store => r.2 = [] ∧ Arg (r.1.map (·.2)) ∧ Overwrites env m.store store) := by
  rcases arg with ⟨rfl, given⟩ | ⟨a, u, rfl, literal, given, scalar, run⟩
  · have none : listArgs (evalOperand prog fuel env) (loadResult (loadOperand prog fuel env) get) drop
        (copied prog k ev) false name [] = pure ([], []) := by
      unfold listArgs
      rcases plain with rfl | rfl <;> rfl
    rw [none]
    exact Executes.pure ⟨rfl, given, Overwrites.refl _ _⟩
  · have same : listOperand (evalOperand prog fuel env) false a = evalOperand prog fuel env a := by
      cases a <;> rfl
    have ran : Executes (do pure (a, ← listOperand (evalOperand prog fuel env) false a) : EvalM (Expr × Operand)) m
        (fun o store => o.1 = a ∧ OperandAt store u o.2 ∧ Overwrites env m.store store) := by
      rw [same]
      exact run.bind fun o s facts => Executes.pure ⟨rfl, facts⟩
    have slice : (sliceOf name).isSome = false := by rcases plain with rfl | rfl <;> rfl
    have rank (o : Operand) (store : Array Value) (held : OperandAt store u o) : listArgRank name a o = 2 := by
      unfold listArgRank
      rw [slice]
      cases a with
      | list t es => exact absurd rfl (literal t es)
      | _ => exact held.rank
    have read (o : Operand) (s : Machine) (held : OperandAt s.store u o) : ReadOnly (do
        match ← loadResult (loadOperand prog fuel env) get o with
        | .ref r => do pure (((none, ← copied prog k ev (← readRef r)), none) : Side × Option Value)
        | .value v => pure ((none, v), none)) s ((none, operandValue s.store o), none) := by
      cases held with
      | val typed =>
        exact (ReadOnly.bind ((OperandAt.val typed).loadExact (m := s) prog fuel env) (ReadOnly.pure (Result.value _) s)).bind
          (ReadOnly.pure _ s)
      | loc slot part typed =>
        refine ReadOnly.bind (ReadOnly.pure _ s) ?_
        refine (readPart slot part typed).bind ?_
        simp only [operandValue, slot, part, Option.bind_some, Option.getD_some]
        exact (copiedScalar typed prog k ev s).bind (ReadOnly.pure _ s)
    have done : Executes (listArgs (evalOperand prog fuel env) (loadResult (loadOperand prog fuel env) get) drop
        (copied prog k ev) false name [a]) m
        (fun r store => r.2 = [] ∧ (∃ o, OperandAt store u o ∧ r.1.map (·.2) = [operandValue store o]) ∧
          Overwrites env m.store store) := by
      unfold listArgs
      rcases plain with rfl | rfl <;> exact listArg_runs a _ _ _ ran rank read
    refine done.weaken fun r store ⟨temps, ⟨o, held, values⟩, grown⟩ => ⟨temps, ?_, grown⟩
    rw [values]
    exact given _ (held.value scalar)

/-- `append` or `pop` on a list, once its arguments are read: the method
runs, then what the call made is released, which is nothing. -/
theorem listCall_plain {equal : Bool → Ty → Side → Side → EvalM Bool} {t v : Ty}
    {operand : Expr → EvalM Operand} {load : Operand → EvalM Result} {drop : Value → EvalM Unit}
    {copy : Value → EvalM Value} {before : EvalM Unit} {finish : EvalM Value → EvalM Unit} {fuel loc cap : Nat}
    {es : Storage Value} {name : Name} {args : List Expr} {m : Machine} {env : Env} {Arg : List Value → Prop}
    {post : Array Value → Prop} (noView : isView t = false)
    (plain : name = "append" ∨ name = "pop")
    (argsRun : Executes (listArgs operand load drop copy false name args) m
      (fun r store => r.2 = [] ∧ Arg (r.1.map (·.2)) ∧ Overwrites env m.store store))
    (dropped : ∀ s, ReadOnly before s ())
    (finished : ∀ r s, Returns v r → Executes (finish (pure r.owned)) s (fun _ store => store = s.store))
    (method : ∀ vs s, Arg vs → Overwrites env m.store s.store →
      (name = "append" ∧ (∃ v, vs = [v]) ∨ name = "pop" ∧ (vs = [] ∨ ∃ v, vs = [v])) ∧
      s.store[loc]? = some (.list es cap) ∧
      Executes (listMethodOn ⟨loc, []⟩ es cap name vs) s (fun r store => Returns v r ∧ post store)) :
    Executes (listCall equal (some t) operand load drop copy none before finish fuel ⟨loc, []⟩ name args) m
      (fun r store => Returns v r ∧ post store) := by
  have notArray : (toArrayLength? name).isSome = false := by rcases plain with rfl | rfl <;> rfl
  have notIter : (name == "__iter__") = false := by rcases plain with rfl | rfl <;> rfl
  have notSpan : extendsBySpan name = false := by rcases plain with rfl | rfl <;> rfl
  have notSlice : (sliceOf name).isSome = false := by rcases plain with rfl | rfl <;> rfl
  have notEqual : heldComparison? (some t) name = none := by
    have other : BinOp.ofMethod name = none := by rcases plain with rfl | rfl <;> rfl
    simp [heldComparison?, other]
  unfold listCall
  simp only [notArray, notIter, notSpan, notSlice, notEqual, Bool.false_and, Bool.or_false, Option.any_some, noView,
    Bool.false_eq_true, ite_false, withMoves]
  refine argsRun.bind ?_
  rintro ⟨ss, ts⟩ s0 ⟨none, given, grown⟩
  cases none
  apply (dropped s0).bindExec
  obtain ⟨shape, slot, run⟩ := method _ s0 given grown
  refine Executes.bind (Executes.releasing (post := fun r store => Returns v r ∧ post store) ?_) ?_
  · exact listMethodRun_plain equal drop copy fuel _ _ ss shape slot run
  rintro r s1 ⟨returned, stored⟩
  have result := returned
  obtain ⟨w, rfl, typed⟩ := returned
  refine (finished _ s1 result).bind fun _ s2 same => ?_
  exact Executes.pure ⟨result, same ▸ stored⟩

end MojoGrimoire.Soundness
