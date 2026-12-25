import MojoGrimoireProofs.Soundness.Ended.Branches

/-!
The statements that only the explicit run has, which end a variable, and the
values that it drops at once where the other run stores them.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}
  {α β γ δ : Type}

/-! # Statements that only the explicit run has -/

theorem Own.unwind {step : EvalM Env} {P : Env → St → Prop} (own : Own t step s P) {release : Env → EvalM Unit}
    {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {st : Stmt} {rest : List Stmt} :
    Own t (unwindStep env release destroy drop st rest step) s P := by
  intro d
  have := own d
  rw [run_unwind_other (step := step)]
  · exact this
  · intro r m e
    rcases this with ⟨m, e'⟩ | ⟨a, st, e', -⟩ <;> rw [e'] at e <;> cases e
  · intro r u m e
    rcases this with ⟨m, e'⟩ | ⟨a, st, e', -⟩ <;> rw [e'] at e <;> cases e

/-- What the explicit run does alone where all that it leaves is known: `x` from `s` runs out of its budget, or gives `a` and
leaves `s'`. -/
def Leaves (t : Thunk (List Name)) (x : EvalM α) (s : St) (a : α) (s' : St) : Prop :=
  ∀ d, (∃ m, x.solo (s.at t d) = (.error (.error .outOfFuel), m)) ∨ x.solo (s.at t d) = (.ok a, s'.at t d)

theorem Own.leaves {x : EvalM α} {a : α} (h : Own t x s fun b s' => b = a ∧ s' = s) : Leaves t x s a s := by
  intro d
  rcases h d with h | ⟨_, _, e, rfl, eq⟩
  · exact .inl h
  · rw [eq] at e; exact .inr e

theorem Leaves.fuel {a : α} {s' : St} : Leaves t (fail .outOfFuel) s a s' := fun _ => .inl ⟨_, rfl⟩

theorem Leaves.bind {x : EvalM α} {f : α → EvalM γ} {a : α} {b : γ} {s' s'' : St} (h : Leaves t x s a s') (next : Leaves t (f a) s' b s'') :
    Leaves t (x >>= f) s b s'' := by
  intro d
  rw [runReadBind]
  rcases h d with ⟨m, e⟩ | e
  · exact .inl ⟨m, by rw [e]⟩
  · rw [e]; exact next d

theorem Leaves.nested (l : Nat) {x : EvalM α} {a : α} {s' : St} (h : Leaves t x s a s') : Leaves t (nested l x) s a s' := by
  intro d
  by_cases enough : l ≤ d
  · rw [run_nested enough]
    rcases h (d - l) with ⟨m, e⟩ | e
    · exact .inl ⟨m, by rw [e]⟩
    · rw [e]
      refine .inr ?_
      change (Except.ok a, s'.at t (d - l + l)) = _
      rw [Nat.sub_add_cancel enough]
  · rw [runReadNested, ite_eq_left (by change d < l; omega)]
    exact .inl ⟨_, rfl⟩

/-- The explicit run first does something alone, whose end is known. -/
theorem Sim.leavesLeft {R : RetPost} {x : EvalM α} {f : α → EvalM γ} {y : Nat → EvalM δ} {a : α} {s' : St} {Q : Post γ δ} (h : Leaves t x s a s')
    (next : Sim t T (f a) y s' S Q R) : Sim t T (x >>= f) y s S Q R := by
  intro d
  rw [runReadBind]
  rcases h d with ⟨m, e⟩ | e
  · rw [e]; exact ⟨0, .fuel⟩
  · rw [e]; exact next d

theorem Sure.leaves {x : EvalM α} {a : α} {s' : St} (h : Sure t x s a s') : Leaves t x s a s' :=
  fun d => .inr (h d)

theorem Leaves.unwind {step : EvalM Env} {e : Env} {s' : St} (leaves : Leaves t step s e s') {release : Env → EvalM Unit}
    {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {st : Stmt} {rest : List Stmt} :
    Leaves t (unwindStep env release destroy drop st rest step) s e s' := by
  intro d
  have := leaves d
  rw [run_unwind_other (step := step)]
  · exact this
  · intro r m e
    rcases this with ⟨m, e'⟩ | e' <;> rw [e'] at e <;> cases e
  · intro r u m e
    rcases this with ⟨m, e'⟩ | e' <;> rw [e'] at e <;> cases e

theorem Sim.unwindLeft {step : EvalM Env} {y : Nat → EvalM β} {Q : Post Env β} {R : RetPost} (sim : Sim t T step y s S Q)
    {release : Env → EvalM Unit}
    {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {st : Stmt} {rest : List Stmt} :
    Sim t T (unwindStep env release destroy drop st rest step) y s S Q R := by
  intro d
  obtain ⟨K, run⟩ := sim d
  refine ⟨K, ?_⟩
  generalize e : step.solo (s.at t d) = p at run
  cases run with
  | fuel => rw [run_unwind_else e (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)]; exact .fuel
  | stuck h => exact .stuck h
  | ok g k h => rw [run_unwind_else e (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)]; exact .ok g k h
  | returned _ k => exact k.elim
  | @hard x _ k h =>
    have no : (∀ r, x ≠ .returned r) ∧ ∀ r u, x ≠ .raised r u := by cases x <;> first | exact k.elim | simp
    rw [run_unwind_else e (by intro _ _ h; cases h; exact no.1 _ rfl) (by intro _ _ _ h; cases h; exact no.2 _ _ rfl)]
    exact .hard k h

omit [NoCopies q] in
/-- The statement that ends a variable. -/
theorem ownDropStmt (sc : Scope s.store S.store h env) {p : Place} (k : Ended.drop h p = some h') (n : Nat) :
    Own t (execStmt q n false env (.drop p)) s fun e s' => e = env ∧ Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [execStmt, Stmt.unmade?]
    have k : Ended.drops [p] h = some h' := by simp [Ended.drops, k]
    refine Own.nested 1 (((ownDropAll sc k n)).and fun _ st f => ?_)
    exact .pure ⟨rfl, f⟩

omit [NoCopies q] in
/-- The statement that ends a variable if it holds a value. -/
theorem ownDropPresent (sc : Scope s.store S.store h env) (all : ∀ (l : Nat) v, s.store[l]? = some v → isStruct v = false → Plain v) {x : Name} {b : Binding}
    (look : env.lookup x = some b) (hx : x ≠ "$frame") (own : lent b = false) (n : Nat) :
    Own t (execStmt q n false env (.dropIfPresent (.var x))) s fun e s' => e = env ∧ Cleared s.store s'.store b.ref.loc := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    obtain ⟨path, mem⟩ := sc.bound _ _ (mem_of_lookup look) hx own
    obtain ⟨⟨v, cell, no⟩, -⟩ := sc.loose _ mem
    have plain := all _ _ cell no
    simp only [execStmt, Stmt.unmade?, dropPresent, bind_assoc]
    refine Own.nested 1 ((ownPlaceRef look n).and fun r st ⟨e, e'⟩ => ?_)
    subst e
    cases (congrArg St.store e' : st = _)
    refine (detInspect path cell).own.and fun v' st ⟨e, e'⟩ => ?_
    subst e
    cases (congrArg St.store e' : st = _)
    have : Own t (do destroyRef b.ref (destroy q n) true; Pure.pure env) s fun e s' => e = env ∧ Cleared s.store s'.store b.ref.loc :=
      (ownDestroyRef path cell q n true (.inr ⟨plain, rfl⟩)).and fun _ st c => .pure ⟨rfl, c⟩
    rcases plain with rfl | fl
    · exact this
    · cases v' <;> first | (simp [Flat] at fl; done) | exact this

/-! # Values that a statement drops at once -/

theorem stuck_bind {w : String} {f : α → EvalM β} : (stuck w >>= f) = stuck w := rfl

/-- What a variable gives in the other run, whether it holds a value or not. -/
theorem simVar {x : EvalM α} {P : α → Prop} (own : Own t x s fun a s' => P a ∧ Fewer h h' env S.store s.store s'.store) (g : Good s S)
    (sc : Scope s.store S.store h env) {y : Name} (k : (h.full y).isSome = true) (st : Bool) :
    Sim t T x (fun N => evalExpr prog N env (.place (.var y)) st) s S fun a w s' S' => P a ∧ Flat w ∧
    Moves h h' env s.store S.store s'.store S'.store := by
  obtain ⟨c, k⟩ := Option.isSome_iff_exists.mp k
  obtain ⟨b, look, path, -, mem, -, hx⟩ := sc.lookup k
  obtain ⟨-, v, cell, no⟩ := sc.loose _ mem
  rcases g.right _ _ cell no with is | fl
  · refine Sim.succ ?_
    simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    refine Sim.rightNested 1 (Sim.bindRight (detPlaceResult look) ?_)
    simp only [Result.read, readRef, lift_bind, bind_assoc]
    refine Sim.bindRight (detInspect path cell).det ?_
    rw [is]
    simp only [readValue, Value.initialized, Value.settled, whole_direct path, Bool.and_false, Bool.or_self, Bool.false_eq_true, ite_false, Bool.not_true, ite_true, lift_bind, bind_assoc]
    refine Sim.bindRight (b := ()) (sureNoted (r := b.ref) (k := .read) (header := false)).det ?_
    exact Sim.bindRight (detGone b.ref).det Sim.stuckRight
  · exact Sim.apart own (detFlat look path fl cell st) fun a st ⟨p, f⟩ => ⟨f.good g rfl rfl, p, fl, f.moves⟩

/-- The result of an expression beside its value in the other run. -/
theorem valueSim {n : Nat} (E : ∀ m < n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) {e : Expr} (st st' : Bool)
    (k : expr q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalResult q n env e false st) (fun N => evalExpr (stripProgram q) N env (stripExpr e) st') s S (ResQ h h' env s S) := by
  by_cases nc : isCall (stripExpr e) = false
  · cases n with
    | zero => exact Sim.fuel
    | succ n =>
      obtain ⟨X, eq, body⟩ := resultBody (fun m hm => (E m (by omega)).1) (E n (by omega)).2 false st st' nofun k nc g sc (t := t) (T := T)
      rw [eq]
      exact .leftNested 1 (body)
  · obtain ⟨a, called, is, -⟩ := call_shape k (by simpa using nc)
    refine Sim.succ ?_
    have sim := Rs.kept st st' k g sc (t := t) (T := T)
    rw [is] at sim ⊢
    simp only [evalExpr_call called.strip]
    refine Sim.rightNested 1 ?_
    have : Sim t T (evalResult q n env e false st >>= Pure.pure) (fun N => valueOf (stripProgram q) N env (evalResult
        (stripProgram q) N env (stripExpr a) false st')) s S
        (ResQ h h' env s S) := sim.bind fun r r' s' S' g' ⟨w, e, e', fl, m⟩ => by
      subst e e'
      exact .pure g' ⟨rfl, fl, m⟩
    simpa using this

omit [NoCopies prog] in
theorem ownInt (n : Nat) (st : Bool) : Own t (evalExpr prog n env (.int 0) st) s fun v s' => v = .intLit 0 ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
    exact Own.nested 1 (.pure ⟨rfl, rfl⟩)

omit [NoCopies q] in
/-- The ends around a value that is not read. -/
theorem ownEndsAlone (sc : Scope s.store S.store h env) {pre early post : List Place} (k : drops
    (pre ++ early ++ post) h = some h') (n : Nat) :
    Own t (evalResult q n env (.withDrops (.int 0) pre early post)) s fun _ s' => Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?, evalReleased]
    refine Own.nested 1 ((ownInt n false).and fun v st ⟨e, e'⟩ => ?_)
    cases (congrArg St.store e' : st = _)
    exact ((ownDropAll sc k n)).and fun _ st f => .pure f

theorem discardWith_other {resolve : Place → EvalM Result} {result : Expr → EvalM Result} {destroy : Value → EvalM Unit} {e : Expr}
    (no : ∀ x, e ≠ .place x) (no' : ∀ x pre early post, e ≠ .withDrops (.place x) pre early post) :
    discardWith resolve result destroy e = (do if let .value v ← result e then destroy v) := by
  unfold discardWith
  split
  · exact absurd rfl (no _)
  · exact absurd rfl (no' _ _ _ _)
  · rfl

/-- A value that is not stored, beside the value that the other run stores. -/
theorem discardStep {n : Nat} (E : ∀ m < n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) {e : Expr} (st' : Bool)
    (k : Ended.discard q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (execStmt q (n + 1) false env (.discard e)) (fun N => evalExpr (stripProgram q) N env (stripExpr e) st') s S
      fun a w s' S' => a = env ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store := by
  simp only [execStmt, Stmt.unmade?, seqRight_eq_bind]
  by_cases isV : ∃ x, e = .place (.var x)
  · obtain ⟨x, rfl⟩ := isV
    simp only [Ended.discard, Option.ite_none_right_eq_some, Option.some.injEq] at k
    obtain ⟨k, rfl⟩ := k
    obtain ⟨c, k'⟩ := Option.isSome_iff_exists.mp k
    obtain ⟨b, look, -⟩ := sc.lookup k'
    rw [stripExpr, stripPlace]
    refine simVar (P := fun a => a = env) ?_ g sc k st'
    refine Own.nested 1 ?_
    simp only [discardWith, bind_assoc, pure_bind]
    exact (ownPlaceResult look n).and fun _ st ⟨_, e⟩ => by
      cases (congrArg St.store e : st = _)
      exact .pure ⟨rfl, .refl sc⟩
  by_cases isW : ∃ x pre early post, e = .withDrops (.place (.var x)) pre early post
  · obtain ⟨x, pre, early, post, rfl⟩ := isW
    simp only [Ended.discard, Option.ite_none_right_eq_some] at k
    obtain ⟨k, k'⟩ := k
    obtain ⟨c, kc⟩ := Option.isSome_iff_exists.mp k
    obtain ⟨b, look, -⟩ := sc.lookup kc
    rw [stripExpr, stripExpr, stripPlace]
    refine simVar (P := fun a => a = env) ?_ g sc k st'
    refine Own.nested 1 ?_
    simp only [discardWith, bind_assoc]
    refine (ownPlaceResult look n).and fun _ st ⟨_, e⟩ => ?_
    cases (congrArg St.store e : st = _)
    simp only [Functor.discard, LawfulFunctor.map_const, Function.comp, bind_map_left]
    exact (ownEndsAlone sc k' n).and fun _ st f => .pure ⟨rfl, f⟩
  have k' : expr q h e = some h' := by
    unfold Ended.discard at k
    split at k
    · exact absurd ⟨_, rfl⟩ isV
    · exact absurd ⟨_, _, _, _, rfl⟩ isW
    · exact k
  have before : ∀ m < n, ExprOk q m := fun m hm => (E m hm).1
  by_cases isP : ∃ p, e = .place p
  · obtain ⟨p, rfl⟩ := isP
    obtain ⟨x, is, full⟩ := place_acc k'
    rw [stripExpr]
    refine .leftNested 1 (Sim.placeRight st' ?_)
    simp only [discardWith, bind_assoc, pure_bind]
    refine (simSight before is full g sc).bind fun a A s' S' g' ⟨_, _, w, _, _, e, e', _, has, fl, m⟩ => ?_
    subst e'
    exact Sim.apart (P := fun a st => a = env ∧ st = s') (.pure ⟨rfl, rfl⟩) (has.read fl true).det fun a st ⟨e, e'⟩ => by
      rw [e']; exact ⟨g', e, fl, m⟩
  by_cases isE : ∃ p pre early post, e = .withDrops (.place p) pre early post
  · obtain ⟨p, pre, early, post, rfl⟩ := isE
    obtain ⟨x, g₁, g₂, is, full, ds, -, ds', -⟩ := place_ends k'
    rw [ends_strip, stripExpr]
    refine .leftNested 1 (Sim.placeRight st' ?_)
    simp only [discardWith, bind_assoc]
    refine (simPlace before is full g sc).bind fun a A s' S' g' ⟨_, _, w, _, _, _, e, e', _, has, fl, m⟩ => ?_
    subst e'
    refine Sim.apart (P := fun a st => a = env ∧ Fewer g₁ h' env S'.store s'.store st.store) ?_ (has.read fl true).det
      fun a st ⟨e, w⟩ => ⟨w.good g' rfl rfl, e, fl, m.trans w.moves⟩
    simp only [Functor.discard, LawfulFunctor.map_const, Function.comp, bind_map_left]
    exact (ownEndsAlone m.scope (by rw [List.append_assoc, drops_append, ds]; exact ds') n).and fun _ st f => .pure ⟨rfl, f⟩
  rw [discardWith_other (fun x is => isP ⟨x, is⟩) fun x pre early post is => isE ⟨x, pre, early, post, is⟩]
  refine .leftNested 1 ?_
  rw [bind_assoc]
  refine (valueSim E Rs false st' k' g sc).thenLeft fun r w s' S' g' ⟨e, fl, m⟩ => ?_
  subst e
  exact ((fl.ownDestroy q n)).and fun _ st e => by
    cases (congrArg St.store e : st = _)
    exact .pure ⟨g', rfl, fl, m⟩

/-- The result of a call that nothing reads, which dies as the call ends, beside the value that the other run stores. -/
theorem unreadStep {n : Nat} (E : ∀ m < n, ExprOk q m ∧ LogicOk q m) (Rs : ResultOk q n) {e : Expr} (st' : Bool)
    (used : ∀ p, stripExpr e ≠ .place p) (k : expr q h e = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (execStmt q (n + 1) false env (.expr e)) (fun N => evalExpr (stripProgram q) N env (stripExpr e) st') s S
      fun a w s' S' => a = env ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store := by
  rw [expr_effect (fun p is => used _ (by rw [is, stripExpr])) (by rintro p rfl; cases shape k with | bare b => cases b)]
  refine .leftNested 1 ?_
  have sim : Sim t T (evalResult q n env e true) (fun N => evalExpr (stripProgram q) N env (stripExpr e) st') s S fun r w s' S' =>
      ∃ v, r = .value v ∧ Flat v ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store := by
    by_cases nc : isCall (stripExpr e) = false
    · cases n with
      | zero => exact Sim.fuel
      | succ n =>
        obtain ⟨X, eq, body⟩ := resultBody (fun m hm => (E m (by omega)).1) (E n (by omega)).2 true false st' (fun _ => used) k nc g sc (t := t) (T := T)
        rw [eq]
        exact .leftNested 1 (body.weaken fun _ w _ _ _ ⟨e, fl, m⟩ => ⟨w, e, fl, fl, m⟩)
    · obtain ⟨a, called, is, -⟩ := call_shape k (by simpa using nc)
      refine Sim.succ ?_
      have sim := Rs true false false st' (fun _ => used) k g sc (t := t) (T := T)
      rw [is] at sim ⊢
      simp only [evalExpr_call called.strip]
      refine Sim.rightNested 1 ?_
      have := sim.bind (f := Pure.pure) (g := fun N r => valueOf (stripProgram q) N env (Pure.pure r)) (Q' := fun r w s' S' =>
          ∃ v, r = .value v ∧ Flat v ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store) fun r r' s' S' g' ⟨v, v', w, e, e', a, b, fl, m⟩ => by
        subst e e'
        cases b.2 rfl
        exact .pure g' ⟨_, rfl, a.1, fl, m⟩
      simpa [valueOf] using this
  refine sim.thenLeft fun r w s' S' g' ⟨v, e, fv, fl, m⟩ => ?_
  subst e
  exact (fv.ownDestroy q n).and fun _ st e => by
    cases (congrArg St.store e : st = _)
    exact .pure ⟨g', rfl, fl, m⟩

end MojoGrimoire.Soundness.Ended
