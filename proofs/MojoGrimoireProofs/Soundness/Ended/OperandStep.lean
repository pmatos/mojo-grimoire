import MojoGrimoireProofs.Soundness.Ended.Expressions

/-!
The evaluator of operands, which leaves a bare variable to be read late.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- The cell of a variable with no value is that of no variable with one. -/
theorem Scope.free {s S : Array Value} (sc : Scope s S h env) {x : Name} (k : h.full x = some false) {b : Binding}
    (look : env.lookup x = some b) : b.ref.loc ∉ held h env := by
  induction sc with
  | nil => cases k
  | @mark h env b' o sc ih =>
    obtain ⟨_, _, _, _, _, _, hx⟩ := sc.lookup k
    rw [held_mark]
    have : (x == "$frame") = false := by simpa using hx
    rw [List.lookup_cons, this] at look
    exact ih k look
  | @var h env y c' b' hy hp ha _ hw hl hs hn sc ih =>
    simp only [held, hy, ite_false, List.mem_append]
    simp only [full_cons, List.lookup_cons, hw.1, Option.isSome_none, Bool.false_eq_true, ite_false] at k look
    split at k
    · rename_i e
      rw [e] at look
      cases look
      simp only [Option.some.injEq] at k
      simp only [k, Bool.false_eq_true, ite_false, List.not_mem_nil, false_or]
      exact fun m => hn (held_sub sc _ m)
    · rename_i e
      have e : (x == y) = false := by simpa using e
      rw [e] at look
      rintro (m | m)
      · obtain ⟨b₂, look₂, -, -, mem, -⟩ := sc.lookup k
        cases look₂.symm.trans look
        split at m
        · simp only [List.mem_singleton] at m
          exact hn (m ▸ mem)
        · cases m
      · exact ih k look m
  | @lent h env y c' t b' hy ha ho hb hc ht hv sc ih =>
    simp only [held, hy, ite_false, hc.1, Bool.false_eq_true, List.nil_append]
    simp only [full_cons, List.lookup_cons] at k look
    split at k
    · simp [ht] at k
    · rename_i e
      have e : (x == y) = false := by simpa using e
      rw [e] at look
      exact ih k look

theorem evalOperand_place {prog : Program} (p : Place) (n : Nat) (env : Env) (st : Bool) : evalOperand prog (n + 1) env (.place p) st =
    nested 1 (do Pure.pure (.ofResult (← placeResult prog n env p))) := by
  simp only [evalOperand, lateElem, Expr.asTransfer]

theorem detOperand {prog : Program} [NoCopies prog] {x : Name} {b : Binding} (look : env.lookup x = some b) :
    Det T (fun n => evalOperand prog n env (.place (.var x))) S (.loc b.ref) S := by
  refine Det.succ ?_
  simp only [evalOperand_place]
  exact Det.nested 1 ((detPlaceResult look).bind .pure)

omit [NoCopies q] in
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

omit [NoCopies q] in
theorem call_temps {f : Name} {args : List Expr} {pre post : List Place} (acc : call q h f args pre post = some h') :
    tempsList args = [] := by
  rw [call] at acc
  split at acc
  · cases acc
  · rename_i no
    simp only [Bool.or_eq_true, not_or] at no
    simpa using no.2

omit [NoCopies q] in
theorem plain_method {f : Name} (k : plainCallee q f = true) : Named f := by
  simp only [plainCallee, Bool.and_eq_true] at k
  simpa [Named] using k.1.1.1.2

/-- The operands that are evaluated as results: no place, and no subscript read late. -/
inductive Computed (prog : Program) : Expr → Prop
  | int (k : Int) : Computed prog (.int k)
  | bool (b : Bool) : Computed prog (.bool b)
  | unary {op : UnOp} {a : Expr} : Computed prog (.unary op a)
  | binary {op : BinOp} {a b : Expr} : Computed prog (.binary op a b)
  | call {f : Name} {args : List Expr} : lateGetter prog f = false → Computed prog (.call f args)
  | method {x m : Name} {args : List Expr} : Computed prog (.method (.var x) m args)

theorem evalOperand_computed {prog : Program} {e : Expr} (is : Computed prog e) (n : Nat) (env : Env) (st : Bool) :
    evalOperand prog (n + 1) env e st = nested 1 (do Pure.pure (.ofResult (← evalResult prog n env e))) ∧
    ∀ pre early post, explicitBuiltinCopy prog env (.withDrops e pre early post) = .withDrops e pre early post →
      evalOperand prog (n + 1) env (.withDrops e pre early post) st =
        nested 1 (do Pure.pure (.ofResult (← evalResult prog n env (.withDrops e pre early post)))) := by
  cases is with
  | call late =>
    refine ⟨by simp only [evalOperand, lateElem, Expr.asTransfer, Expr.movedApart?, Interp.lateCall, late, Bool.false_eq_true, ite_false],
      fun pre early post same => ?_⟩
    have same : (Expr.withDrops (.call _ _) pre early post).asTransfer = _ := same
    simp only [evalOperand, lateElem, same, Expr.movedApart?, Interp.lateCall, late, Bool.false_eq_true, ite_false]
  | method =>
    refine ⟨by simp only [evalOperand, lateElem, Expr.asTransfer, Expr.movedApart?, Interp.lateCall], fun pre early post same => ?_⟩
    have same : (Expr.withDrops (.method (.var _) _ _) pre early post).asTransfer = _ := same
    simp only [evalOperand, lateElem, same, Expr.movedApart?, Interp.lateCall]
  | _ =>
    refine ⟨?_, fun pre early post _ => ?_⟩ <;>
      simp only [evalOperand, lateElem, Expr.asTransfer, Expr.movedApart?, Expr.takenReceiver?, Interp.lateCall]

omit [NoCopies q] in
theorem computed_strip {e : Expr} (is : Computed q e) (plain : ∀ f args, e = .call f args → Named f) :
    Computed (stripProgram q) (stripExpr e) := by
  cases is with
  | call late => rw [stripExpr]; exact .call (lateGetter_of_none _ (plain _ _ rfl).1)
  | method => rw [stripExpr, stripPlace]; constructor
  | _ => rw [stripExpr]; constructor

/-- A place that is only located, which is a variable that may hold no value, an element or a field. -/
inductive Located (q : Program) (h : Held) : Place → Name → Held → Prop
  | var {x : Name} {c : Bool} : h.full x = some c → Located q h (.var x) x h
  | elem {x : Name} {i : Expr} {g : Held} : Names q h (.index (.var x) i) x g → g.full x = some true → Located q h (.index (.var x) i) x g
  | field {p : Place} {f : Name} : h.at (.field p f) = some (.leaf true) → Located q h (.field p f) (root p) h

omit [NoCopies q] in
/-- A place that is located may be read once the check says so of its variable. -/
theorem Located.seen {p : Place} {x : Name} {g : Held} (is : Located q h p x g) (k : Ready g x) : Names q h p x g ∧ Seen g x p := by
  cases is with
  | var full =>
    refine ⟨.var _, .inl (k.resolve_right fun k => ?_)⟩
    rw [full_struct k] at full; cases full
  | elem is k => exact ⟨is, .inl k⟩
  | field leaf => exact ⟨.field leaf, .inr ⟨_, _, rfl⟩⟩

/-- What an operand is that the check accepts, and what of it is read late. -/
inductive Operation (q : Program) (h h' : Held) : Expr → Option Late → Prop
  | place {p : Place} {x : Name} : Located q h p x h' → Operation q h h' (.place p) (some ⟨x, []⟩)
  | last {p d p' : Place} {x : Name} {ds ps : List Place} : Located q h p x h' →
      Operation q h h' (.withDrops (.withDrops (.place p) [] [] (d :: ds)) [] [] (p' :: ps)) (some ⟨x, d :: ds⟩)
  | ends {p : Place} {pre early post : List Place} : expr q h (.withDrops (.place p) pre early post) = some h' →
      (∀ x g, Names q h p x g → h'.full x = some false) → Operation q h h' (.withDrops (.place p) pre early post) none
  | value {e a : Expr} : expr q h e = some h' → Computed q a → (∀ f args, a = .call f args → Named f) →
      stripExpr e = stripExpr a → (e = a ∨ ∃ pre early post, e = .withDrops a pre early post) → Operation q h h' e none

omit [NoCopies q] in
theorem computed {a : Expr} (b : Bare a) (noPlace : ∀ p, a ≠ .place p) (noList : ∀ t es, a ≠ .list t es)
    (plain : ∀ f args, a = .call f args → plainCallee q f = true) :
    Computed q a ∧ ∀ f args, a = .call f args → Named f := by
  refine ⟨?_, fun f args e => plain_method (plain f args e)⟩
  cases b with
  | place => exact absurd rfl (noPlace _)
  | list => exact absurd rfl (noList _ _)
  | call => exact .call (lateGetter_of_none _ (plain_method (plain _ _ rfl)).1)
  | _ => constructor

omit [NoCopies q] in
theorem operand_cases {e : Expr} {l : Option Late} (acc : operand q h e = some (h', l)) : Operation q h h' e l := by
  have full {x : Name} (k : (h.full x).isSome = true) : ∃ c, h.full x = some c := Option.isSome_iff_exists.mp k
  have element {x : Name} {i : Expr} (acc : expr q h (.place (.index (.var x) i)) = some h') : Located q h (.index (.var x) i) x h' := by
    obtain ⟨y, is, k⟩ := place_acc acc
    cases is with
    | elem list acc => exact .elem (.elem list acc) (by simpa [Seen] using k)
  have field {p : Place} {f : Name} (acc : expr q h (.place (.field p f)) = some h') : Located q h (.field p f) (root p) h' := by
    obtain ⟨y, is, -⟩ := place_acc acc
    cases is with
    | field leaf => exact .field leaf
  unfold operand at acc
  split at acc
  · split at acc
    · rename_i some; cases acc
      obtain ⟨c, k⟩ := full some
      exact .place (.var k)
    · cases acc
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at acc
    obtain ⟨_, acc, rfl, rfl⟩ := acc
    exact .place (element acc)
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at acc
    obtain ⟨_, acc, rfl, rfl⟩ := acc
    exact .place (field acc)
  · split at acc
    · split at acc
      · rename_i some; cases acc
        obtain ⟨c, k⟩ := full some
        exact .last (.var k)
      · cases acc
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at acc
      obtain ⟨_, acc, rfl, rfl⟩ := acc
      exact .last (element acc)
    · cases acc
  · cases acc
  · simp only [Option.bind_eq_some_iff] at acc
    obtain ⟨g, acc, k⟩ := acc
    split at k
    · rename_i free; cases k
      exact .ends acc fun _ _ is => by cases is; simpa using free
    · cases k
  · simp only [Option.bind_eq_some_iff] at acc
    obtain ⟨g, acc, k⟩ := acc
    split at k
    · rename_i free; cases k
      exact .ends acc fun _ _ is => by cases is; simpa using free
    · cases k
  · cases acc
  · cases acc
  · rename_i noVar noElem noField _ noTwice noEnds noEnds' noList noList'
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at acc
    obtain ⟨_, acc, rfl, rfl⟩ := acc
    have called {a : Expr} {pre post : List Place} {k : Held} (acc : calls q h a pre post = some k) (f : Name) (args : List Expr)
        (e : a = .call f args) : plainCallee q f = true := by subst e; exact call_method acc
    cases shape acc with
    | twice => exact absurd rfl (noTwice _ _ _ _ _ _ _)
    | bare b =>
      have := computed (q := q) b (by rintro p rfl; cases b with | place is => cases is with
          | var => exact noVar _ rfl
          | elem => exact noElem _ _ rfl
          | field => exact noField _ _ rfl) (fun t es e => noList t es e)
        fun f args e => called (pre := []) (post := []) (by subst e; simpa only [expr, calls] using acc) f args e
      exact .value acc this.1 this.2 rfl (.inl rfl)
    | @ends a pre early post b =>
      have := computed (q := q) b (by rintro p rfl; cases b with | place is => cases is with
          | var => exact noEnds _ _ _ _ rfl
          | elem => exact noEnds' _ _ _ _ _ rfl
          | field => simp [expr] at acc) (fun t es e => noList' t es _ _ _ (by rw [e]))
        fun f args e => called (pre := pre) (post := early ++ post) (by subst e; simpa only [expr, calls] using acc) f args e
      exact .value acc this.1 this.2 ends_strip (.inr ⟨_, _, _, rfl⟩)

omit [NoCopies q] in
/-- Where the place of an operand leads. -/
theorem simLocate {n : Nat} (E : ∀ m < n, ExprOk q m) {p : Place} {x : Name} (is : Located q h p x h')
    (good : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (placeResult q n env p) (fun N => placeResult (stripProgram q) N env (stripPlace p)) s S fun a A s' S' =>
      ∃ b r, env.lookup x = some b ∧ Leads s'.store S'.store b r ∧ a = .ref r ∧ A = .ref r ∧
        Moves h h' env s.store S.store s'.store S'.store := by
  cases is with
  | var k =>
    obtain ⟨b, look, path, -⟩ := sc.lookup k
    rw [stripPlace]
    refine Sim.apart (ownPlaceResult look n) (detPlaceResult look) fun a st ⟨e, e'⟩ => ?_
    rw [e']
    exact ⟨good, b, b.ref, look, .inl ⟨path, sc.owns k look, rfl, .inl path⟩, e, rfl, .refl sc⟩
  | elem is k =>
    exact (simSight E is (.inl k) good sc).weaken fun a A s' S' _ ⟨b, r, _, look, leads, e, e', _, _, _, m⟩ =>
      ⟨b, r, look, leads, e, e', m⟩
  | field leaf =>
    exact (simSight E (.field leaf) (.inr ⟨_, _, rfl⟩) good sc).weaken fun a A s' S' _ ⟨b, r, _, look, leads, e, e', _, _, _, m⟩ =>
      ⟨b, r, look, leads, e, e', m⟩

omit [NoCopies q] in
/-- An operand that is evaluated as a result: both runs have its value. -/
theorem valueOperand {n : Nat} (Rs : ResultOk q n) {e a : Expr} (acc : expr q h e = some h')
    (is : Computed q a) (plain : ∀ f args, a = .call f args → Named f) (strip : stripExpr e = stripExpr a)
    (way : e = a ∨ ∃ pre early post, e = .withDrops a pre early post) (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalOperand q (n + 1) env e) (fun N => evalOperand (stripProgram q) (N + 1) env (stripExpr e)) s S fun o O s' S' =>
      ∃ w, Flat w ∧ o = .val w ∧ O = .val w ∧ Moves h h' env s.store S.store s'.store S'.store := by
  have left : evalOperand q (n + 1) env e = nested 1 (do Pure.pure (.ofResult (← evalResult q n env e))) := by
    rcases way with rfl | ⟨pre, early, post, rfl⟩
    · exact (evalOperand_computed is n env _).1
    · exact (evalOperand_computed is n env _).2 pre early post (ends_explicit acc q env)
  have right N := (evalOperand_computed (computed_strip is plain) N env false).1
  rw [← strip] at right
  rw [left]
  simp only [right]
  refine Sim.nested 1 1 ((Rs.kept _ _ acc g sc).bind fun r r' s' S' g ⟨w, e, e', f, m⟩ => ?_)
  subst e e'
  exact .pure g ⟨w, f, rfl, rfl, m⟩

omit [NoCopies q] in
/-- The element of a list is no element of an `Int`. -/
theorem Names.noInt {prog : Program} {p : Place} {x : Name} {g : Held} {pre early post : List Place} (is : Names q h p x g)
    (sc : Scope s.store S.store h env) : lateElem prog env (.withDrops (.place p) pre early post) = none := by
  cases is with
  | var => rfl
  | elem list =>
    obtain ⟨b, u, look, ty⟩ := sc.isList list
    simp [lateElem, Interp.placeTy, look, ty, Ty.isNum]
  | field => rfl

omit [NoCopies q] in
/-- A place with ends around it is evaluated as a result. -/
theorem evalOperand_ends {prog : Program} {p : Place} {x : Name} {g : Held} {pre early post : List Place} (is : Names q h p x g)
    (sc : Scope s.store S.store h env)
    (same : explicitBuiltinCopy prog env (.withDrops (.place p) pre early post) = .withDrops (.place p) pre early post) (n : Nat) (st : Bool) :
    evalOperand prog (n + 1) env (.withDrops (.place p) pre early post) st =
      nested 1 (do Pure.pure (.ofResult (← evalResult prog n env (.withDrops (.place p) pre early post)))) := by
  have same : (Expr.withDrops (.place p) pre early post).asTransfer = _ := same
  simp only [evalOperand, is.noInt sc, same, Expr.movedApart?, Interp.lateCall]

/-- The explicit run has the value of an operand that the other run reads late: nothing changes it there any more. -/
theorem Pair.ends {s S s' S' s'' : Array Value} {x : Name} {b : Binding} {r : Ref} {w : Value} (free : h'.full x = some false)
    (look : env.lookup x = some b) (wi : Within r b) (has : Has S' r w) (f : Flat w) (m : Moves h h' env s S s' S') :
    Pair s'' S' h' env none (.val w) (.loc r) := by
  refine ⟨w, f, rfl, .inr ⟨r, rfl, has, ?_, ?_⟩⟩
  · rw [wi.1]; exact m.scope.free free look
  · obtain ⟨_, cell, -⟩ := has
    exact (List.getElem?_eq_some_iff.mp (by simpa using cell)).1

/-- The operands, from the results. -/
theorem operandStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m) (Rs : ResultOk q n) : OperandOk q (n + 1) := by
  intro env h h' e l s S t T acc g sc
  refine Sim.succ ?_
  cases operand_cases acc with
  | place is =>
    rw [stripExpr]
    simp only [evalOperand_place]
    refine Sim.nested 1 1 ((simLocate (fun m hm => E m (Nat.le_of_lt hm)) is g sc).bind
      fun a A s' S' g ⟨b, r, look, leads, e, e', m⟩ => ?_)
    subst e e'
    exact .pure g ⟨⟨b, r, look, leads, rfl, .inr ⟨rfl, rfl⟩⟩, m⟩
  | @last p d p' x ds ps is =>
    rw [ends_strip, ends_strip, stripExpr]
    have left : evalOperand q (n + 1) env (.withDrops (.withDrops (.place p) [] [] (d :: ds)) [] [] (p' :: ps)) =
        nested 1 (evalOperand q n env (.place p) >>= lastCopy (dropAll q n env) (d :: ds)) := by
      simp only [evalOperand, lateElem, Expr.asTransfer, Expr.takenReceiver?, Expr.movedApart?, Interp.lateCall]
    rw [left]
    simp only [evalOperand_place]
    refine Sim.nested 1 1 ?_
    cases n with
    | zero => exact Sim.fuel
    | succ n =>
    rw [evalOperand_place]
    refine Sim.thenLeft (Q := fun o O s' S' => ∃ b r, env.lookup x = some b ∧ Leads s'.store S'.store b r ∧ o = .loc r ∧ O = .loc r ∧
      Moves h h' env s.store S.store s'.store S'.store) (.leftNested 1 ((simLocate (fun m hm => E m (by omega)) is g sc).bind
      fun a A s' S' g ⟨b, r, look, leads, e, e', m⟩ => ?_)) fun o O s' S' g ⟨b, r, look, leads, e, e', m⟩ => ?_
    · subst e e'
      exact .pure g ⟨b, r, look, leads, rfl, rfl, m⟩
    · subst e e'
      exact .pure ⟨g, ⟨b, r, look, leads, rfl, .inl rfl⟩, m⟩
  | @ends p pre early post acc' free =>
    obtain ⟨x, g₁, _, is, -, -, -, -, same⟩ := place_ends acc'
    rw [ends_strip, stripExpr, evalOperand_ends is sc (same q env)]
    simp only [evalOperand_place]
    refine Sim.nested 1 1 ((endsResult (fun m hm => E m (Nat.le_of_lt hm)) false false acc' g sc).bind
      fun a A s' S' g ⟨y, g₂, b, r, w, is, look, wi, e, e', has, f, m⟩ => ?_)
    subst e e'
    exact .pure g ⟨.ends (free y g₂ is) look wi has f m, m⟩
  | value acc' is plain strip way =>
    exact (valueOperand Rs acc' is plain strip way g sc).weaken fun o O s' S' _ ⟨w, f, e, e', m⟩ =>
      ⟨⟨w, f, e, .inl e'⟩, m⟩

end MojoGrimoire.Soundness.Ended
