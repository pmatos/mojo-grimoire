import MojoGrimoireProofs.Soundness.Ended.Logic
import MojoGrimoireProofs.Soundness.ScalarProgram

/-!
How a call makes the frame of each argument, and one argument in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program}
  {α β γ δ : Type} {c : Nat} {Q : Post α β} {R : RetPost}

/-- How an argument waits for its operand. -/
def wait (own : Bool) (o : Operand) : Pending := if own then .copy o else .load o

theorem waits_wait (own : Bool) (o : Operand) : Waits own (wait own o) o := by cases own <;> simp [Waits, wait]

/-- What becomes of a result as an argument. -/
def waitResult (own : Bool) (r : Result) : Pending :=
  if own then .copy (.ofResult r) else match r with | .ref r => .load (.loc r) | .value v => .arg (.value v)

/-- Whether an expression is read as an operand when it is an argument. -/
inductive Placed : Expr → Prop
  | var (x : Name) : Placed (.place (.var x))
  | last (x : Name) (d p : Place) (ds ps : List Place) :
      Placed (.withDrops (.withDrops (.place (.var x)) [] [] (d :: ds)) [] [] (p :: ps))

variable {prog : Program} {callee : Name} {rest : List Expr} {locate : Place → EvalM Ref} {eval : Expr → EvalM Value}
  {opd : Expr → EvalM Operand} {result copyResult : Expr → EvalM Result} {load : Pending → EvalM Arg}
  {made : List Pending} {prm : Param} {a : Expr}

theorem prepare_frame (plain : calleeMethod callee = none) (conv : prm.conv ≠ .ref) :
    prepareCallArg prog env callee rest locate eval opd result copyResult load made prm a =
      (if made.isEmpty then id else releasing (made.forM (dropPendingArg defer)))
        (prepareArg prog env locate opd result copyResult prm a >>= intElemArg prog env prm a) := by
  have setter : setterCallee callee = false := by unfold setterCallee; rw [plain]; simp
  have ref : (prm.conv == .ref) = false := by simpa using conv
  have opd' : assignedOperand false rest eval opd = opd := by funext e; simp [assignedOperand]
  unfold prepareCallArg
  simp only [setter, ref, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false, opd', bind_pure]
  split <;> rfl

theorem prepare_mut (conv : prm.conv = .mutable) (x : Name) :
    (prepareArg prog env locate opd result copyResult prm (.place (.var x)) >>= intElemArg prog env prm (.place (.var x))) =
      (do Pure.pure (.arg (.place (← locate (.var x))))) := by
  simp only [prepareArg, conv, Expr.asTransfer, Interp.intElem, passedByValue_mutable prog conv, Bool.false_eq_true,
    ite_false, bind_assoc, pure_bind,
    intElemArg, intElemAt, Bool.false_and]

theorem prepare_operand (scalar : scalarParam prm = true) (conv : prm.conv ≠ .mutable) (is : Placed a) :
    (prepareArg prog env locate opd result copyResult prm a >>= intElemArg prog env prm a) =
      (do Pure.pure (wait (prm.conv == .owned) (← opd a))) := by
  have byValue := passedByValue_byValue (prog := prog) scalar conv
  rcases (scalarParam_parts scalar).1 with c | c | c
  · cases is <;> simp [prepareArg, c, Expr.asTransfer, Expr.takenReceiver?, byValue, intElemArg, wait, lateTemp,
      lateOperand, Expr.dyingAfter?,
      Interp.lateCall]
  · cases is <;> simp [prepareArg, c, Expr.asTransfer, Expr.takenReceiver?, intElemArg, wait, lateOperand, Expr.dyingAfter?]
  · exact absurd c conv

/-- The arguments that are evaluated as results. -/
inductive Valued (prog : Program) : Expr → Prop
  | plain {a : Expr} : Computed prog a → Valued prog a
  | ends {a : Expr} {pre early post : List Place} : Computed prog a → Valued prog (.withDrops a pre early post)
  | var {x : Name} {pre early post : List Place} : (Expr.withDrops (.place (.var x)) pre early post).movedVar? = none →
      Valued prog (.withDrops (.place (.var x)) pre early post)

theorem Valued.facts (is : Valued prog a) : a.asTransfer = a ∧ lateOperand prog env a = false ∧ lateTemp prog env a = none ∧
    Interp.lateCall prog a = none ∧ Interp.lateElem prog env a = none ∧ (∀ p, a ≠ .place p) ∧ (∀ p, a ≠ .transfer p) ∧
      (∀ t es, a ≠ .list t es) ∧
    (∀ t es p e d, a ≠ .withDrops (.list t es) p e d) ∧ ∀ x e, a ≠ .temp x e := by
  cases is with
  | plain is =>
    cases is with
    | call late => simp [Expr.asTransfer, lateOperand, Expr.dyingAfter?, Interp.lateCall, lateElem, lateTemp, late]
    | _ => simp [Expr.asTransfer, lateOperand, Expr.dyingAfter?, Interp.lateCall, lateElem, lateTemp]
  | ends is =>
    cases is with
    | call late => simp [Expr.asTransfer, Expr.takenReceiver?, lateOperand, Expr.dyingAfter?, Interp.lateCall, lateElem, lateTemp, late]
    | _ => simp [Expr.asTransfer, Expr.takenReceiver?, lateOperand, Expr.dyingAfter?, Interp.lateCall, lateElem, lateTemp]
  | var m =>
    refine ⟨ends_transfer m prog env, ?_⟩
    simp [lateOperand, Expr.dyingAfter?, Interp.lateCall, lateElem, lateTemp]

theorem prepare_result (scalar : scalarParam prm = true) (conv : prm.conv ≠ .mutable) (is : Valued prog a) :
    (prepareArg prog env locate opd result copyResult prm a >>= intElemArg prog env prm a) =
      (do Pure.pure (waitResult (prm.conv == .owned) (← (if prm.conv == .owned then copyResult else result) a))) := by
  have byValue := passedByValue_byValue (prog := prog) scalar conv
  obtain ⟨tr, late, temp, lc, le, place, transfer, list, list', temp'⟩ := is.facts (env := env)
  rcases (scalarParam_parts scalar).1 with c | c | c
  · have own : (prm.conv == .owned) = false := by rw [c]; rfl
    cases is with
    | plain is =>
      cases is <;> simp only [prepareArg, c, tr, late, temp, Bool.false_eq_true, ite_false, bind_assoc, byValue, ite_true] <;>
        (congr 1; funext r; cases r <;> simp [waitResult, intElemArg])
    | ends is =>
      cases is <;> simp only [prepareArg, c, tr, late, temp, Bool.false_eq_true, ite_false, bind_assoc, byValue, ite_true] <;>
        (congr 1; funext r; cases r <;> simp [waitResult, intElemArg])
    | var m =>
      simp only [prepareArg, c, tr, late, temp, Bool.false_eq_true, ite_false, bind_assoc, byValue, ite_true]
      congr 1; funext r; cases r <;> simp [waitResult, intElemArg]
  · have own : (prm.conv == .owned) = true := by rw [c]; rfl
    cases is with
    | plain is =>
      cases is <;> simp [prepareArg, c, tr, late, waitResult, intElemArg]
    | ends is =>
      cases is <;> simp [prepareArg, c, tr, late, waitResult, intElemArg]
    | var m => simp [prepareArg, c, tr, late, waitResult, intElemArg]
  · exact absurd c conv

theorem waits_result (own : Bool) (w : Value) : Waits own (waitResult own (.value w)) (.val w) := by
  cases own
  · exact .inr ⟨w, rfl, rfl⟩
  · rfl

theorem run_releasing {x : EvalM α} {a : EvalM Unit} {m : Machine} (h : ∀ r M, x.run m ≠ (.error (.raised r), M)) :
    (releasing a x).run m = x.run m := by
  unfold Interp.releasing
  rw [runReadBind]
  change (tryCatch x _ : EvalM α).run m = _
  rw [runTryCatch]
  generalize x.run m = p at h ⊢
  obtain ⟨r, M⟩ := p
  cases r with
  | ok a => rfl
  | error e => cases e <;> first | rfl | exact absurd rfl (h _ _)

theorem Sim.releasingLeft {x : EvalM α} {y : EvalM β} {a : EvalM Unit} (h : Sim t T c x y s S Q R) :
    Sim t T c (Interp.releasing a x) y s S Q R := by
  intro d D hd
  have := h d D hd
  by_cases no : ∀ r M, x.run (s.at t d) ≠ (.error (.raised r), M)
  · rw [run_releasing no]; exact this
  · simp only [ne_eq, Classical.not_forall, Classical.not_not] at no
    obtain ⟨r, M, e⟩ := no
    rw [e] at this
    generalize y.run (S.at T D) = q at this ⊢
    cases this with
    | stuck => exact .stuck
    | hard h => exact h.elim

theorem Sim.releasingRight {x : EvalM α} {y : EvalM β} {a : EvalM Unit} (h : Sim t T c x y s S Q R) :
    Sim t T c x (Interp.releasing a y) s S Q R := by
  intro d D hd
  have := h d D hd
  by_cases no : ∀ r M, y.run (S.at T D) ≠ (.error (.raised r), M)
  · rw [run_releasing no]; exact this
  · simp only [ne_eq, Classical.not_forall, Classical.not_not] at no
    obtain ⟨r, M, e⟩ := no
    rw [e] at this
    generalize x.run (s.at t d) = q at this ⊢
    cases this with
    | fuel => exact .fuel
    | hard h => exact h.elim

/-- The result of `e` with a unit less. -/
def lowerResult (prog : Program) (n : Nat) (env : Env) (e : Expr) : EvalM Result :=
  match n with | 0 => fail .outOfFuel | k + 1 => evalResult prog k env e

/-- What an error releases of the arguments made so far. -/
theorem Sim.framed {x : EvalM α} {y : EvalM β} (i j : Bool) {a b : EvalM Unit} (sim : Sim t T c x y s S Q R) : Sim t T c
    ((if i then id else Interp.releasing a) x) ((if j then id else Interp.releasing b) y) s S Q R := by
  have left : Sim t T c ((if i then id else Interp.releasing a) x) y s S Q R := by
    split
    · exact sim
    · exact sim.releasingLeft
  cases j
  · exact Sim.releasingRight left
  · exact left

/-- An argument that a parameter takes by value. -/
theorem argStep {n N : Nat} (O : OperandOk q n) (Rs : ResultOk q n) (Rs' : ∀ k, n = k + 1 → ResultOk q k) (hN : 8 * n + 4 ≤ N)
    (scalar : scalarParam prm = true) (conv : prm.conv ≠ .mutable) (plain : calleeMethod callee = none) {l : Option Late}
    (acc : operand q h a = some (h', l)) (g : Good s S) (sc : Scope s.store S.store h env)
    {rest rest' : List Expr} {made made' : List Pending} {locate locate' : Place → EvalM Ref} {eval eval' : Expr → EvalM Value}
    {load load' : Pending → EvalM Arg} {result copy result' copy' : Expr → EvalM Result} (er : ∀ a, result a = evalResult q n env a)
    (ec : ∀ a, copy a = lowerResult q n env a)
    (er' : ∀ a, result' a = evalResult (stripProgram q) N env a)
    (ec' : ∀ a, copy' a = lowerResult (stripProgram q) N env a) :
    Sim t T 4 (prepareCallArg q env callee rest locate eval (evalOperand q n env) result copy load made prm a)
      (prepareCallArg (stripProgram q) env callee rest' locate' eval' (evalOperand (stripProgram q) N env) result' copy'
        load' made' prm (stripExpr a)) s S
      fun p P s' S' => ∃ o O, Waits (prm.conv == .owned) p o ∧ Waits (prm.conv == .owned) P O ∧ Pair S'.store h' env l o O ∧
        Moves h h' env s.store S.store s'.store S'.store := by
  obtain rfl := funext er; obtain rfl := funext ec; obtain rfl := funext er'; obtain rfl := funext ec'
  have noRef : prm.conv ≠ .ref := by
    rcases (scalarParam_parts scalar).1 with c | c | c <;> rw [c] <;> decide
  rw [prepare_frame plain noRef, prepare_frame plain noRef]
  refine Sim.framed _ _ ?_
  rcases operand_cases acc with ⟨x, rfl, rfl, rfl, c, k⟩ | ⟨x, d, ds, p, ps, rfl, rfl, rfl, c, k⟩ | ⟨x, pre, early,
    post, rfl, acc', rfl, k⟩ |
    ⟨rfl, acc', b, is, plain', strip, way⟩
  · rw [stripExpr, stripPlace, prepare_operand scalar conv (.var x), prepare_operand scalar conv (.var x)]
    have sim := (O (N := N) (by omega) (t := t) (T := T) acc g sc).more (Nat.zero_le 4)
    rw [stripExpr, stripPlace] at sim
    exact sim.bind fun o O s' S' g ⟨p, m⟩ => .pure g ⟨o, O, waits_wait .., waits_wait .., p, m⟩
  · have sim := (O (N := N) (by omega) (t := t) (T := T) acc g sc).more (Nat.zero_le 4)
    rw [stripExpr, stripExpr, stripExpr, stripPlace] at sim ⊢
    rw [prepare_operand scalar conv (.last ..), prepare_operand scalar conv (.var x)]
    exact sim.bind fun o O s' S' g ⟨p, m⟩ => .pure g ⟨o, O, waits_wait .., waits_wait .., p, m⟩
  · obtain ⟨b, v, at1, -⟩ := sc.at1 (ends_read acc')
    rw [stripExpr, stripExpr, stripPlace, prepare_result scalar conv (.var (expr_ends acc').1), prepare_operand scalar conv (.var x)]
    have own : Own t 0 ((if prm.conv == .owned then (lowerResult q n env)
        else (evalResult q n env ·)) (.withDrops (.place (.var x)) pre early post)) s
        fun w s' => w = .value v ∧ Fewer h h' env S.store s.store s'.store := by
      split
      · cases n with
        | zero => exact Own.fuel
        | succ k => exact ownVarEnds sc acc' at1 k false false
      · exact ownVarEnds sc acc' at1 n false false
    refine Sim.apart (own.and fun r st eq => .pure (P := fun p s' => p = waitResult (prm.conv == .owned) (.value v) ∧
      Fewer h h' env S.store s.store s'.store) (by exact ⟨by rw [eq.1], eq.2⟩)) ((detOperand at1.look
        (by omega)).bind .pure) (by omega) fun o st ⟨e, f⟩ => ?_
    refine ⟨f.good g rfl rfl, .val v, .loc b.ref, by rw [e]; exact waits_result .., waits_wait ..,
      ⟨v, at1.flat, rfl, .inr ⟨b.ref, rfl, at1.path,
      at1.cell, f.scope.free k at1.look, (List.getElem?_eq_some_iff.mp (by simpa using at1.cell)).1⟩⟩, f.moves⟩
  · have left : Valued q a := by
      rcases way with rfl | ⟨pre, early, post, rfl⟩
      · exact .plain is
      · exact .ends is
    have right : Valued (stripProgram q) (stripExpr a) := by
      rw [strip]; exact .plain (computed_strip is plain')
    rw [prepare_result scalar conv left, prepare_result scalar conv right]
    have sim : Sim t T 4 ((if prm.conv == .owned then (lowerResult q n env)
        else (evalResult q n env ·)) a) ((if prm.conv == .owned then (lowerResult (stripProgram q) N env)
        else (evalResult (stripProgram q) N env ·)) (stripExpr a)) s S (RessQ h h' env s S) := by
      split
      · obtain ⟨M, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
        cases n with
        | zero => exact Sim.fuel
        | succ k => exact (Rs' k rfl (by omega) _ _ _ acc' g sc).more (by omega)
      · exact (Rs (by omega) _ _ _ acc' g sc).more (by omega)
    refine sim.bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_
    subst e e'
    exact .pure g ⟨.val w, .val w, waits_result .., waits_result .., ⟨w, f, rfl, .inl rfl⟩, m⟩

end MojoGrimoire.Soundness.Ended
