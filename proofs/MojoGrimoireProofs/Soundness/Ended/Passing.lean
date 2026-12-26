import MojoGrimoireProofs.Soundness.Ended.Logic
import MojoGrimoireProofs.Soundness.ScalarProgram
import MojoGrimoireProofs.Soundness.Uncopied
import MojoGrimoireProofs.Soundness.ViewedLiterals

/-!
How a call makes the frame of each argument, and one argument in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- How an argument waits for its operand. -/
def wait (own : Bool) (o : Operand) : Pending := if own then .copy o else .load o

theorem waits_wait (own : Bool) (o : Operand) : Waits own (wait own o) o := by cases own <;> simp [Waits, wait]

/-- What becomes of a result as an argument. -/
def waitResult (own : Bool) (r : Result) : Pending :=
  if own then .copy (.ofResult r) else match r with | .ref r => .load (.loc r) | .value v => .arg (.value v)

/-- Whether an expression is read as an operand when it is an argument. -/
inductive Placed : Expr → Prop
  | place (p : Place) : Placed (.place p)
  | last (p d p' : Place) (ds ps : List Place) : Placed (.withDrops (.withDrops (.place p) [] [] (d :: ds)) [] [] (p' :: ps))

variable {prog : Program} [NoCopies prog] {callee : Name} {rest : List Expr} {locate : Place → EvalM Ref} {eval : Expr → EvalM Value}
  {opd : Expr → EvalM Operand} {result copyResult : Expr → EvalM Result} {load : Pending → EvalM Arg}
  {made : List (Pending × Expr)} {prm : Param} {a : Expr}

/-- An argument that is no variable given at its last use by a move, and no value that `T(copy=x)` makes. -/
def Unmoved (a : Expr) : Prop := a.moved? = none ∧ Uncopied a

omit [NoCopies prog] in
theorem prepare_frame (plain : Named callee) (conv : prm.conv ≠ .ref) (still : Unmoved a) :
    prepareCallArg prog env callee rest locate eval opd result copyResult load made prm a =
      (if made.isEmpty then id else releasing (made.forM (deferMade env)))
        (prepareArg prog env locate opd result copyResult prm a >>= intElemArg prog env prm a) := by
  have setter : setterCallee callee = false := by
    simp [setterCallee, Check.pairedCallee_of_none getterFor plain.1]
  have same : argumentOf prog env a = a := still.2.argument prog env
  have ref : (prm.conv == .ref) = false := by simpa using conv
  have opd' : assignedOperand false rest eval opd = opd := by funext e; simp [assignedOperand]
  unfold prepareCallArg
  simp only [setter, ref, same, ite_self, still.1, plain.2, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false, opd', bind_pure]
  cases prm.conv == .owned && standsForPack prm.name <;> split <;> rfl

omit [NoCopies prog] in
theorem prepare_mut (conv : prm.conv = .mutable) (x : Name) :
    (prepareArg prog env locate opd result copyResult prm (.place (.var x)) >>= intElemArg prog env prm (.place (.var x))) =
      (do Pure.pure (.arg (.place (← locate (.var x))))) := by
  simp only [prepareArg, Param.viewsLiteral, conv, Expr.asTransfer, Interp.intElem, passedByValue_mutable prog conv, Bool.false_eq_true,
    ite_false, bind_assoc, pure_bind,
    intElemArg, intElemAt, Bool.false_and]

omit [NoCopies prog] in
theorem prepare_operand (scalar : scalarParam prm = true) (conv : prm.conv ≠ .mutable) (is : Placed a) :
    (prepareArg prog env locate opd result copyResult prm a >>= intElemArg prog env prm a) =
      (do Pure.pure (wait (prm.conv == .owned) (← opd a))) := by
  have byValue := passedByValue_byValue (prog := prog) scalar conv
  have views := viewsLiteral_plain (scalar_noView scalar)
  rcases (scalarParam_parts scalar).1 with c | c | c
  · cases is <;> simp [prepareArg, views, c, Expr.asTransfer, Expr.takenReceiver?, byValue, intElemArg, wait, lateTemp,
      lateOperand, Expr.dyingAfter?,
      Interp.lateCall]
  · cases is <;> simp [prepareArg, views, c, Expr.asTransfer, Expr.takenReceiver?, intElemArg, wait, lateOperand, Expr.dyingAfter?]
  · exact absurd c conv

/-- The arguments that are evaluated as results. -/
inductive Valued (prog : Program) (env : Env) : Expr → Prop
  | plain {a : Expr} : Computed prog a → Valued prog env a
  | ends {a : Expr} {pre early post : List Place} : Computed prog a →
      (Expr.withDrops a pre early post).asTransfer = .withDrops a pre early post → Valued prog env (.withDrops a pre early post)
  | place {p : Place} {pre early post : List Place} :
      (Expr.withDrops (.place p) pre early post).asTransfer = .withDrops (.place p) pre early post →
      Interp.lateElem prog env (.withDrops (.place p) pre early post) = none → Valued prog env (.withDrops (.place p) pre early post)

omit [NoCopies prog] in
theorem Valued.facts (is : Valued prog env a) : a.asTransfer = a ∧ lateOperand prog env a = false ∧ lateTemp prog env a = none ∧
    Interp.lateCall prog a = none ∧ Interp.lateElem prog env a = none ∧ (∀ p, a ≠ .place p) ∧ (∀ p, a ≠ .transfer p) ∧
      (∀ t es, a ≠ .list t es) ∧
    (∀ t es p e d, a ≠ .withDrops (.list t es) p e d) ∧ ∀ x e, a ≠ .temp x e := by
  cases is with
  | plain is =>
    cases is with
    | call late => simp [Expr.asTransfer, lateOperand, Expr.dyingAfter?, Expr.movedApart?, Interp.lateCall, lateElem, lateTemp, late]
    | _ => simp [Expr.asTransfer, lateOperand, Expr.dyingAfter?, Expr.movedApart?, Interp.lateCall, lateElem, lateTemp]
  | ends is same =>
    refine ⟨same, ?_⟩
    cases is with
    | call late => simp [lateOperand, Expr.dyingAfter?, Expr.movedApart?, Interp.lateCall, lateElem, lateTemp, late]
    | _ => simp [lateOperand, Expr.dyingAfter?, Expr.movedApart?, Interp.lateCall, lateElem, lateTemp]
  | place same elem => exact ⟨same, by simp [lateOperand, Expr.dyingAfter?, Expr.movedApart?, Interp.lateCall, elem], by simp [lateTemp],
      by simp [Interp.lateCall], elem, by simp⟩

omit [NoCopies prog] in
theorem prepare_result (scalar : scalarParam prm = true) (conv : prm.conv ≠ .mutable) (is : Valued prog env a) :
    (prepareArg prog env locate opd result copyResult prm a >>= intElemArg prog env prm a) =
      (do Pure.pure (waitResult (prm.conv == .owned) (← (if prm.conv == .owned then copyResult else result) a))) := by
  have byValue := passedByValue_byValue (prog := prog) scalar conv
  have views := viewsLiteral_plain (scalar_noView scalar)
  obtain ⟨tr, late, temp, lc, le, place, transfer, list, list', temp'⟩ := is.facts
  rcases (scalarParam_parts scalar).1 with c | c | c
  · have own : (prm.conv == .owned) = false := by rw [c]; rfl
    cases is with
    | plain is =>
      cases is <;> simp only [prepareArg, views, c, tr, late, temp, Bool.false_eq_true, ite_false, bind_assoc, byValue, ite_true] <;>
        (congr 1; funext r; cases r <;> simp [waitResult, intElemArg])
    | ends is _ =>
      cases is <;> simp only [prepareArg, views, c, tr, late, temp, Bool.false_eq_true, ite_false, bind_assoc, byValue, ite_true] <;>
        (congr 1; funext r; cases r <;> simp [waitResult, intElemArg])
    | place =>
      simp only [prepareArg, views, c, tr, late, temp, Bool.false_eq_true, ite_false, bind_assoc, byValue, ite_true]
      congr 1; funext r; cases r <;> simp [waitResult, intElemArg]
  · have own : (prm.conv == .owned) = true := by rw [c]; rfl
    cases is with
    | plain is =>
      cases is <;> simp [prepareArg, views, c, tr, late, waitResult, intElemArg]
    | ends is _ =>
      cases is <;> simp [prepareArg, views, c, tr, late, waitResult, intElemArg]
    | place => simp [prepareArg, views, c, tr, late, waitResult, intElemArg]
  · exact absurd c conv

theorem waits_result (own : Bool) (w : Value) : Waits own (waitResult own (.value w)) (.val w) := by
  cases own
  · exact .inr ⟨w, rfl, rfl⟩
  · rfl

/-- The result of `e` with a unit less. -/
def lowerResult (prog : Program) (n : Nat) (env : Env) (e : Expr) : EvalM Result :=
  match n with | 0 => fail .outOfFuel | k + 1 => evalResult prog k env e

omit [NoCopies q] in
/-- No argument that the check follows is given by a move, or made by `T(copy=x)`. -/
theorem operand_still {l : Option Late} (acc : operand q h a = some (h', l)) :
    Unmoved a ∧ Unmoved (stripExpr a) := by
  have computed {p : Program} {b : Expr} (is : Computed p b) (plain : ∀ f args, b = .call f args → Named f)
      (pre early post : List Place) : Unmoved b ∧ Unmoved (.withDrops b pre early post) := by
    cases is with
    | call => exact ⟨⟨rfl, .call (plain _ _ rfl).2 _⟩, rfl, .ends (plain _ _ rfl).2 _ _ _ _⟩
    | _ => exact ⟨⟨rfl, rfl, nofun, nofun⟩, rfl, rfl, nofun, nofun⟩
  have moved {e : Expr} (same : e.asTransfer = e) : e.moved? = none := by
    unfold Expr.moved?
    split
    · split
      · rename_i eq; simp [Expr.asTransfer, eq] at same
      · rfl
    · rfl
  cases operand_cases acc with
  | place => rw [stripExpr]; exact ⟨⟨rfl, .place _⟩, rfl, .place _⟩
  | last => rw [ends_strip, ends_strip, stripExpr]; exact ⟨⟨rfl, rfl, nofun, nofun⟩, rfl, .place _⟩
  | ends acc' free =>
    obtain ⟨_, _, _, _, -, -, -, -, same⟩ := place_ends acc'
    rw [ends_strip, stripExpr]
    exact ⟨⟨moved (same q []), rfl, nofun, nofun⟩, rfl, .place _⟩
  | value acc' is plain' strip way =>
    rw [strip]
    refine ⟨?_, (computed (computed_strip is plain') ?_ [] [] []).1⟩
    · rcases way with rfl | ⟨pre, early, post, rfl⟩
      · exact (computed is plain' [] [] []).1
      · exact (computed is plain' pre early post).2
    · intro f args e
      cases is <;> rw [stripExpr] at e <;> cases e
      exact plain' _ _ rfl

/-- An argument that a parameter takes by value. -/
theorem argStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m) (O : OperandOk q n) (Rs : ResultOk q n) (Rs' : ∀ k, n = k + 1 → ResultOk q k)
    (scalar : scalarParam prm = true) (conv : prm.conv ≠ .mutable) (plain : Named callee) {l : Option Late}
    (acc : operand q h a = some (h', l)) (g : Good s S) (sc : Scope s.store S.store h env)
    {rest rest' : List Expr} {made made' : List (Pending × Expr)} {locate : Place → EvalM Ref} {locate' : Nat → Place → EvalM Ref}
    {eval : Expr → EvalM Value} {eval' : Nat → Expr → EvalM Value} {load : Pending → EvalM Arg} {load' : Nat → Pending → EvalM Arg}
    {result copy : Expr → EvalM Result} {result' copy' : Nat → Expr → EvalM Result} (er : ∀ a, result a = evalResult q n env a)
    (ec : ∀ a, copy a = lowerResult q n env a)
    (er' : ∀ N a, result' N a = evalResult (stripProgram q) N env a)
    (ec' : ∀ N a, copy' N a = lowerResult (stripProgram q) N env a) :
    Sim t T (prepareCallArg q env callee rest locate eval (evalOperand q n env) result copy load made prm a)
      (fun N => prepareCallArg (stripProgram q) env callee rest' (locate' N) (eval' N) (evalOperand (stripProgram q) N env) (result' N) (copy' N)
        (load' N) made' prm (stripExpr a)) s S
      fun p P s' S' => ∃ o O, Waits (prm.conv == .owned) p o ∧ Waits (prm.conv == .owned) P O ∧ Pair s'.store S'.store h' env l o O ∧
        Moves h h' env s.store S.store s'.store S'.store := by
  obtain rfl := funext er; obtain rfl := funext ec; obtain rfl := funext fun N => funext (er' N); obtain rfl := funext fun N => funext (ec' N)
  have noRef : prm.conv ≠ .ref := by
    rcases (scalarParam_parts scalar).1 with c | c | c <;> rw [c] <;> decide
  obtain ⟨still, still'⟩ := operand_still acc
  simp only [prepare_frame plain noRef still, prepare_frame plain noRef still']
  refine Sim.framed _ _ ?_
  cases operand_cases acc with
  | place =>
    rw [stripExpr]
    simp only [prepare_operand scalar conv (.place _)]
    have sim := O (t := t) (T := T) acc g sc
    rw [stripExpr] at sim
    exact sim.bind fun o O s' S' g ⟨p, m⟩ => .pure g ⟨o, O, waits_wait .., waits_wait .., p, m⟩
  | last =>
    have sim := O (t := t) (T := T) acc g sc
    rw [ends_strip, ends_strip, stripExpr] at sim ⊢
    simp only [prepare_operand scalar conv (.last ..), prepare_operand scalar conv (.place _)]
    exact sim.bind fun o O s' S' g ⟨p, m⟩ => .pure g ⟨o, O, waits_wait .., waits_wait .., p, m⟩
  | @ends p pre early post acc' free =>
    obtain ⟨x, g₁, _, is, -, -, -, -, same⟩ := place_ends acc'
    rw [ends_strip, stripExpr, prepare_result scalar conv (.place (same q env) (is.noInt sc))]
    simp only [prepare_operand scalar conv (.place _)]
    have own : Sim t T ((if prm.conv == .owned then (lowerResult q n env)
        else (evalResult q n env ·)) (.withDrops (.place p) pre early post))
        (fun N => placeResult (stripProgram q) N env (stripPlace p)) s S (SpotEnds (q := q) p false h h' env s S) := by
      split
      · cases n with
        | zero => exact Sim.fuel
        | succ k => exact endsResult (fun m hm => E m (by omega)) false false acc' g sc
      · exact endsResult (fun m hm => E m (by omega)) false false acc' g sc
    refine Sim.succ ?_
    simp only [evalOperand_place]
    have located := ((own.bind (f := Pure.pure) (g := fun _ r => Pure.pure (Operand.ofResult r))
      (Q' := fun a O s' S' => ∃ w, a = .value w ∧ Pair s'.store S'.store h' env none (.val w) O ∧ Moves h h' env s.store S.store s'.store S'.store)
      fun a A s' S' g ⟨y, g₂, b, r, w, is, look, wi, e, e', has, f, m⟩ => by
        subst e e'
        exact .pure g ⟨w, rfl, .ends (free y g₂ is) look wi has f m, m⟩).rightNested 1)
    simp only [bind_pure] at located
    refine located.bind fun a O s' S' g ⟨w, e, p, m⟩ => ?_
    subst e
    exact .pure g ⟨.val w, O, waits_result .., waits_wait .., p, m⟩
  | @value _ b acc' is plain' strip way =>
    have left : Valued q env a := by
      rcases way with rfl | ⟨pre, early, post, rfl⟩
      · exact .plain is
      · exact .ends is (ends_explicit acc' q env)
    have right : Valued (stripProgram q) env (stripExpr a) := by
      rw [strip]; exact .plain (computed_strip is plain')
    simp only [prepare_result scalar conv left, prepare_result scalar conv right]
    have sim : Sim t T ((if prm.conv == .owned then (lowerResult q n env)
        else (evalResult q n env ·)) a) (fun N => (if prm.conv == .owned then (lowerResult (stripProgram q) N env)
        else (evalResult (stripProgram q) N env ·)) (stripExpr a)) s S (RessQ h h' env s S) := by
      split
      · refine Sim.succ ?_
        cases n with
        | zero => exact Sim.fuel
        | succ k => exact (ResultOk.kept (Rs' k rfl) _ _ acc' g sc)
      · exact Rs.kept _ _ acc' g sc
    refine sim.bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_
    subst e e'
    exact .pure g ⟨.val w, .val w, waits_result .., waits_result .., ⟨w, f, rfl, .inl rfl⟩, m⟩

end MojoGrimoire.Soundness.Ended
