import MojoGrimoireProofs.Soundness.Ended.Expressions

/-!
The evaluator of operands, which leaves a bare variable to be read late.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program}
  {α β γ δ : Type} {c : Nat} {Q : Post α β} {R : RetPost}

/-- The cell of a variable with no value is that of no variable with one. -/
theorem Scope.free {s S : Array Value} (sc : Scope s S h env) {x : Name} (k : h.lookup x = some false) {b : Binding}
    (look : env.lookup x = some b) : b.ref.loc ∉ held h env := by
  induction sc with
  | nil => simp at k
  | @mark h env b' o sc ih =>
    obtain ⟨_, _, _, _, _, _, hx⟩ := sc.lookup k
    rw [held_mark]
    have : (x == "$frame") = false := by simpa using hx
    rw [List.lookup_cons, this] at look
    exact ih k look
  | @var h env y c' b' hy hp ha hl hs hn sc ih =>
    simp only [held, hy, ite_false, List.mem_append]
    simp only [List.lookup_cons] at k look
    split at k
    · rename_i e
      rw [e] at look
      cases k; cases look
      simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_or]
      exact fun m => hn (held_sub sc _ m)
    · rename_i e
      rw [e] at look
      rintro (m | m)
      · obtain ⟨b₂, look₂, -, -, mem, -⟩ := sc.lookup k
        cases look₂.symm.trans look
        split at m
        · simp only [List.mem_singleton] at m
          exact hn (m ▸ mem)
        · cases m
      · exact ih k look m

theorem evalOperand_var {prog : Program} {x : Name} (n : Nat) (env : Env) : evalOperand prog (n + 1) env (.place (.var x)) =
    nested 1 (do Pure.pure (.ofResult (← placeResult prog n env (.var x)))) := by
  simp only [evalOperand, lateElem, Expr.asTransfer]

theorem detOperand {prog : Program} {x : Name} {b : Binding} (look : env.lookup x = some b) {n : Nat} (hn : 2 ≤ n) :
    Det T 2 (evalOperand prog n env (.place (.var x))) S (.loc b.ref) S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [evalOperand_var]
  exact Det.nested 1 (k := 1) ((detPlaceResult look (by omega)).bind .pure)

theorem ownOperand {prog : Program} {x : Name} {b : Binding} (look : env.lookup x = some b) (n : Nat) :
    Own t 0 (evalOperand prog n env (.place (.var x))) s fun o s' => o = .loc b.ref ∧ s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    rw [evalOperand_var]
    refine (Own.nested 1 (k := 0) ((ownPlaceResult look n).and fun r st eq => ?_)).weaken (Nat.zero_le _) fun _ _ h => h
    obtain ⟨rfl, eq⟩ := eq
    exact .pure ⟨rfl, eq⟩

/-- The callee of a call that the check accepts is no method. -/
theorem call_method {f : Name} {args : List Expr} {pre post : List Place} (acc : call q h f args pre post = some h') :
    plainCallee q f = true := by
  rw [call] at acc
  split at acc
  · cases acc
  · rename_i no
    cases e : plainCallee q f
    · exact absurd (by rw [e]; rfl) no
    · rfl

theorem call_temps {f : Name} {args : List Expr} {pre post : List Place} (acc : call q h f args pre post = some h') :
    tempsList args = [] := by
  rw [call] at acc
  split at acc
  · cases acc
  · rename_i no
    simp only [Bool.or_eq_true, not_or] at no
    simpa using no.2

theorem plain_method {f : Name} (k : plainCallee q f = true) : calleeMethod f = none := by
  simp only [plainCallee, Bool.and_eq_true] at k
  simpa using k.1.1.1.2

/-- The operands that are evaluated as results: no place, and no subscript read late. -/
inductive Computed (prog : Program) : Expr → Prop
  | int (k : Int) : Computed prog (.int k)
  | bool (b : Bool) : Computed prog (.bool b)
  | unary {op : UnOp} {a : Expr} : Computed prog (.unary op a)
  | binary {op : BinOp} {a b : Expr} : Computed prog (.binary op a b)
  | call {f : Name} {args : List Expr} : lateGetter prog f = false → Computed prog (.call f args)

theorem evalOperand_computed {prog : Program} {e : Expr} (is : Computed prog e) (n : Nat) (env : Env) :
    evalOperand prog (n + 1) env e = nested 1 (do Pure.pure (.ofResult (← evalResult prog n env e))) ∧
    ∀ pre early post, evalOperand prog (n + 1) env (.withDrops e pre early post) =
      nested 1 (do Pure.pure (.ofResult (← evalResult prog n env (.withDrops e pre early post)))) := by
  cases is with
  | call late =>
    refine ⟨?_, fun pre early post => ?_⟩ <;>
      simp only [evalOperand, lateElem, Expr.asTransfer, Expr.takenReceiver?, Interp.lateCall, late, Bool.false_eq_true, ite_false]
  | _ =>
    refine ⟨?_, fun pre early post => ?_⟩ <;>
      simp only [evalOperand, lateElem, Expr.asTransfer, Expr.takenReceiver?, Interp.lateCall]

theorem computed_strip {e : Expr} (is : Computed q e) (plain : ∀ f args, e = .call f args → calleeMethod f = none) :
    Computed (stripProgram q) (stripExpr e) := by
  cases is with
  | call late => rw [stripExpr]; exact .call (lateGetter_of_none _ (plain _ _ rfl))
  | _ => rw [stripExpr]; constructor

/-- What an operand is that the check gives nothing late for. -/
theorem operand_cases {e : Expr} {l : Option Late} (acc : operand q h e = some (h', l)) :
    (∃ x, e = .place (.var x) ∧ h' = h ∧ l = some ⟨x, []⟩ ∧ ∃ c, h.lookup x = some c) ∨
    (∃ x d ds p ps, e = .withDrops (.withDrops (.place (.var x)) [] [] (d :: ds)) [] [] (p :: ps) ∧ h' = h ∧ l = some ⟨x, d :: ds⟩ ∧
      ∃ c, h.lookup x = some c) ∨
    (∃ x pre early post, e = .withDrops (.place (.var x)) pre early post ∧ expr q h e = some h' ∧ l = none ∧ h'.lookup x = some false) ∨
    (l = none ∧ expr q h e = some h' ∧ ∃ a, Computed q a ∧ (∀ f args, a = .call f args → calleeMethod f = none) ∧
      stripExpr e = stripExpr a ∧ (e = a ∨ ∃ pre early post, e = .withDrops a pre early post)) := by
  match e with
  | .place (.var x) =>
    simp only [operand] at acc
    split at acc
    · rename_i some; cases acc
      exact .inl ⟨x, rfl, rfl, rfl, Option.isSome_iff_exists.mp some⟩
    · cases acc
  | .withDrops (.place (.var x)) pre early post =>
    simp only [operand, Option.bind_eq_some_iff] at acc
    obtain ⟨g, acc, k⟩ := acc
    split at k
    · rename_i free; cases k
      exact .inr (.inr (.inl ⟨x, pre, early, post, rfl, acc, rfl, by simpa using free⟩))
    · cases k
  | .withDrops (.withDrops a b c d) p r u =>
    right; left
    cases p <;> cases r <;> cases u <;> cases b <;> cases c <;> try (simp [operand] at acc; done)
    match a, d with
    | .place (.var x), d :: ds =>
      simp only [operand] at acc
      split at acc
      · rename_i some; cases acc
        exact ⟨x, d, ds, _, _, rfl, rfl, rfl, Option.isSome_iff_exists.mp some⟩
      · cases acc
    | _, [] => simp [operand] at acc
    | .place (.field ..), _ :: _ | .place (.index ..), _ :: _ | .place (.transferred ..), _ :: _ | .place (.deref ..), _ :: _
    | .int _, _ :: _ | .bool _, _ :: _ | .unary .., _ :: _ | .binary .., _ :: _ | .call .., _ :: _ | .num _, _ :: _ | .str _, _ :: _
    | .transfer _, _ :: _ | .copy _, _ :: _ | .method .., _ :: _ | .list .., _ :: _ | .listInit .., _ :: _ | .funRef _, _ :: _
    | .callValue .., _ :: _ | .temp .., _ :: _ | .withDrops .., _ :: _ => simp [operand] at acc
  | .int _ | .bool _ | .unary .. | .binary .. =>
    simp only [operand, Option.map_eq_some_iff] at acc
    obtain ⟨g, acc, k⟩ := acc
    cases k
    exact .inr (.inr (.inr ⟨rfl, acc, _, by constructor, by simp, rfl, .inl rfl⟩))
  | .call f args =>
    simp only [operand, Option.map_eq_some_iff] at acc
    obtain ⟨g, acc, k⟩ := acc
    cases k
    have none := plain_method (call_method (by simpa only [expr] using acc))
    exact .inr (.inr (.inr ⟨rfl, acc, _, .call (lateGetter_of_none _ none), by simpa using none, rfl, .inl rfl⟩))
  | .withDrops (.int _) .. | .withDrops (.bool _) .. | .withDrops (.unary ..) .. | .withDrops (.binary ..) .. =>
    simp only [operand, Option.map_eq_some_iff] at acc
    obtain ⟨g, acc, k⟩ := acc
    cases k
    exact .inr (.inr (.inr ⟨rfl, acc, _, by constructor, by simp, ends_strip, .inr ⟨_, _, _, rfl⟩⟩))
  | .withDrops (.call f args) .. =>
    simp only [operand, Option.map_eq_some_iff] at acc
    obtain ⟨g, acc, k⟩ := acc
    cases k
    have none := plain_method (call_method (by simpa only [expr] using acc))
    exact .inr (.inr (.inr ⟨rfl, acc, .call f args, .call (lateGetter_of_none _ none), by simpa using none,
      ends_strip, .inr ⟨_, _, _, rfl⟩⟩))
  | .num _ | .str _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .funRef _ | .callValue .. | .temp ..
  | .place (.field ..) | .place (.index ..) | .place (.transferred ..) | .place (.deref ..) => simp [operand, expr] at acc
  | .withDrops (.num _) .. | .withDrops (.str _) .. | .withDrops (.transfer _) .. | .withDrops (.copy _) ..
  | .withDrops (.method ..) .. | .withDrops (.list ..) .. | .withDrops (.listInit ..) .. | .withDrops (.funRef _) ..
  | .withDrops (.callValue ..) .. | .withDrops (.temp ..) .. | .withDrops (.place (.field ..)) .. | .withDrops (.place (.index ..)) ..
  | .withDrops (.place (.transferred ..)) .. | .withDrops (.place (.deref ..)) .. => simp [operand, expr] at acc

/-- The operands, from the results. -/
theorem operandStep {n : Nat} (Rs : ResultOk q n) : OperandOk q (n + 1) := by
  intro N hN env h h' e l s S t T acc g sc
  obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rcases operand_cases acc with ⟨x, rfl, rfl, rfl, c, k⟩ | ⟨x, d, ds, p, ps, rfl, rfl, rfl, c, k⟩ | ⟨x, pre, early,
    post, rfl, acc', rfl, k⟩ |
    ⟨rfl, acc', a, is, plain, strip, way⟩
  · obtain ⟨b, look, path, -⟩ := sc.lookup k
    rw [stripExpr, stripPlace]
    have own : Own t 1 (evalOperand q (n + 1) env (.place (.var x))) s fun o s' => o = .loc b.ref ∧ s' = s := by
      rw [evalOperand_var]
      refine (Own.nested 1 (k := 0) ((ownPlaceResult look n).and fun r st eq => ?_)).weaken (by omega) fun _ _ h => h
      obtain ⟨rfl, eq⟩ := eq
      exact .pure ⟨rfl, eq⟩
    refine Sim.apart own (detOperand look (by omega)) (by omega) fun o st ⟨e, e'⟩ => ?_
    rw [e']
    exact ⟨g, ⟨b, look, path, rfl, .inr ⟨e, rfl⟩⟩, .refl sc⟩
  · obtain ⟨b, look, path, -⟩ := sc.lookup k
    rw [stripExpr, stripExpr, stripExpr, stripPlace]
    have own : Own t 1 (evalOperand q (n + 1) env (.withDrops (.withDrops (.place (.var x)) [] [] (d :: ds)) [] [] (p :: ps))) s
        fun o s' => o = .last b.ref (d :: ds) ∧ s' = s := by
      simp only [evalOperand, lateElem, Expr.asTransfer, Expr.takenReceiver?, Interp.lateCall]
      refine (Own.nested 1 (k := 0) ((ownOperand look n).and fun r st eq => ?_)).weaken (by omega) fun _ _ h => h
      obtain ⟨rfl, eq⟩ := eq
      exact .pure ⟨rfl, eq⟩
    refine Sim.apart own (detOperand look (by omega)) (by omega) fun o st ⟨e, e'⟩ => ?_
    rw [e']
    exact ⟨g, ⟨b, look, path, rfl, .inl e⟩, .refl sc⟩
  · obtain ⟨b, v, at1, -⟩ := sc.at1 (ends_read acc')
    rw [stripExpr, stripExpr, stripPlace]
    have own : Own t 1 (evalOperand q (n + 1) env (.withDrops (.place (.var x)) pre early post)) s
        fun o s' => o = .val v ∧ Fewer h h' env S.store s.store s'.store := by
      have same : (Expr.withDrops (.place (.var x)) pre early post).asTransfer = .withDrops (.place (.var x)) pre early post :=
        ends_transfer (expr_ends acc').1 q env
      simp only [evalOperand, lateElem, same, Interp.lateCall]
      refine (Own.nested 1 (k := 0) ((ownVarEnds sc acc' at1 n false false).and fun r st eq => ?_)).weaken (by omega) fun _ _ h => h
      obtain ⟨rfl, f⟩ := eq
      exact .pure ⟨rfl, f⟩
    refine Sim.apart own (detOperand at1.look (by omega)) (by omega) fun o st ⟨e, f⟩ => ?_
    exact ⟨f.good g rfl rfl, ⟨v, at1.flat, e, .inr ⟨b.ref, rfl, at1.path, at1.cell, f.scope.free k at1.look,
      (List.getElem?_eq_some_iff.mp (by simpa using at1.cell)).1⟩⟩, f.moves⟩
  · have left : evalOperand q (n + 1) env e = nested 1 (do Pure.pure (.ofResult (← evalResult q n env e))) := by
      rcases way with rfl | ⟨pre, early, post, rfl⟩
      · exact (evalOperand_computed is n env).1
      · exact (evalOperand_computed is n env).2 pre early post
    have right := (evalOperand_computed (computed_strip is plain) N env).1
    rw [← strip] at right
    rw [left, right]
    refine Sim.nested 1 1 (by omega) ((Rs (by omega) _ _ _ acc' g sc).bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_)
    subst e e'
    exact .pure g ⟨⟨w, f, rfl, .inl rfl⟩, m⟩

end MojoGrimoire.Soundness.Ended
