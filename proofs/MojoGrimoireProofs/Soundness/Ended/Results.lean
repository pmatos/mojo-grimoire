import MojoGrimoireProofs.Soundness.Ended.Places
import MojoGrimoireProofs.Soundness.Ended.SilentMoves

/-!
The evaluator of results, from the others.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- Two operands that are read with the places are read in order. -/
theorem loadPair_two {call : GetterCall} {load : Operand → EvalM Value} {lit : Bool} {x y : Operand} (hx : x.rank = 2)
    (hy : y.rank = 2) : loadPair call load lit x y = (do let v ← load x; let w ← load y; Pure.pure (v, w)) := by
  have two : loadFirst Operand.rank load [x, y] (stage := stageWith call) = [x, y].mapM load := by
    unfold loadFirst
    simp [hx, hy]
  cases y <;> first
    | (simp [Operand.rank] at hy; done)
    | (unfold loadPair
       simp only [Bool.and_false, Bool.false_eq_true, ite_false, two, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind])

omit [NoCopies q] in
/-- The explicit run ends values, the other does nothing. -/
theorem Sim.ends {x : EvalM Value} {y : Nat → EvalM Value} {ps : List Place} {n : Nat} {g h' : Held}
    (sim : Sim t T x y s S (ValQ h g env s S)) (ds : drops ps g = some h') :
    Sim t T (do let v ← x; dropAll q n env ps; Pure.pure (Result.value v)) y s S (ResQ h h' env s S) := by
  refine sim.thenLeft fun v w s' S' g ⟨e, f, m⟩ => ?_
  refine ((ownDropAll m.scope ds n)).and fun _ st fewer => .pure ⟨?_, ?_⟩
  · exact fewer.good g rfl rfl
  · subst e; exact ⟨rfl, f, m.trans fewer.moves⟩

/-- Whether an expression is a call, of a function or of a method. -/
def isCall : Expr → Bool
  | .call .. | .method .. => true
  | _ => false

theorem ends_strip {a : Expr} {pre early post : List Place} : stripExpr (.withDrops a pre early post) = stripExpr a := by
  rw [stripExpr]

theorem strip_length (es : List Expr) : (stripExprs es).length = es.length := by
  induction es with
  | nil => rw [stripExprs]
  | cons e es ih => rw [stripExprs, List.length_cons, List.length_cons, ih]

/-- The calls that the check knows. -/
inductive Called : Expr → Prop
  | call {f : Name} {args : List Expr} : Called (.call f args)
  | method {x m : Name} {args : List Expr} : listMethod m args.length = true → Called (.method (.var x) m args)

theorem Called.strip {a : Expr} (is : Called a) : Called (stripExpr a) := by
  cases is with
  | call => rw [stripExpr]; exact .call
  | method m => rw [stripExpr, stripPlace]; exact .method (by rwa [strip_length])

omit [NoCopies q] in
/-- What the check says of a method first. -/
theorem method_acc {x m : Name} {args : List Expr} {pre post : List Place} (acc : method q h x m args pre post = some h') :
    tempsList args = [] ∧ h.list x = true ∧ listMethod m args.length = true ∧ h.full x = some true ∧ ownsInits q false = false ∧ ∃ g ls g₁ g₂,
      written q h args = some (g, ls) ∧ loads ls g = some g₁ ∧ drops pre g₁ = some g₂ ∧ g₂.full x = some true ∧ drops post g₂ = some h' := by
  rw [method] at acc
  split at acc
  · cases acc
  · rename_i no
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
    obtain ⟨_, k, ⟨g, ls⟩, k₁, _, ⟨g₂, ⟨g₁, k₂, k₃⟩, k₄⟩, k₅⟩ := acc
    obtain ⟨rfl, k⟩ := read_some k
    obtain ⟨rfl, k₄⟩ := read_some k₄
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at no
    exact ⟨by simpa using no.1.1.2, no.1.2, no.2, k, no.1.1.1, g, ls, g₁, _, k₁, k₂, k₃, k₄, k₅⟩

omit [NoCopies q] in
theorem calls_called {a : Expr} {pre post : List Place} (acc : calls q h a pre post = some h') : Called a := by
  unfold calls at acc
  split at acc
  · exact .call
  · exact .method (method_acc acc).2.2.1
  · cases acc

/-- A call is evaluated as it is written. -/
theorem Called.explicit {a : Expr} (is : Called a) (prog : Program) (env : Env) : explicitBuiltinCopy prog env a = a := by
  cases is with
  | call => rfl
  | method m =>
    unfold explicitBuiltinCopy
    split
    · rename_i e
      cases e
      simp [listMethod] at m
    · rfl

omit [NoCopies q] in
theorem drops_vars : ∀ {ps : List Place} {h h' : Held}, drops ps h = some h' → ∀ p ∈ ps, ∃ x, p = .var x
  | [], _, _, _ => by simp
  | p :: ps, h, h', k => by
    simp only [Ended.drops, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨g, k, k'⟩ := k
    intro p' m
    cases m with
    | head => cases p <;> first | exact ⟨_, rfl⟩ | (simp [Ended.drop] at k)
    | tail _ m => exact drops_vars k' p' m

omit [NoCopies q] in
theorem calls_explicit {a : Expr} {pre early post : List Place} (acc : calls q h a pre (early ++ post) = some h') (prog : Program) (env : Env) :
    explicitBuiltinCopy prog env (.withDrops a pre early post) = .withDrops a pre early post := by
  unfold calls at acc
  split at acc
  · exact call_ends_same fun _ _ e => by subst e; exact call_unsame acc
  · obtain ⟨-, -, -, -, -, _, _, _, _, -, -, k, -⟩ := method_acc acc
    have vars := drops_vars k
    simp only [explicitBuiltinCopy, Expr.asTransfer]
    unfold Expr.takenReceiver?
    split
    · rename_i e
      split at e
      · obtain ⟨_, e⟩ := vars _ (.head _); cases e
      · cases e
    · rfl
  · cases acc

omit [NoCopies q] in
/-- An expression that is a call without its ends. -/
theorem call_shape {e : Expr} (acc : expr q h e = some h') (is : isCall (stripExpr e) = true) :
    ∃ a, Called a ∧ stripExpr e = stripExpr a ∧ ((e = a ∧ calls q h a [] [] = some h') ∨
      ∃ pre early post, e = .withDrops a pre early post ∧ calls q h a pre (early ++ post) = some h') := by
  have one {a : Expr} (acc : calls q h a [] [] = some h') : ∃ b, Called b ∧ stripExpr a = stripExpr b ∧ ((a = b ∧ calls q h b [] [] = some h') ∨
      ∃ pre early post, a = .withDrops b pre early post ∧ calls q h b pre (early ++ post) = some h') :=
    ⟨a, calls_called acc, rfl, .inl ⟨rfl, acc⟩⟩
  have two {a : Expr} {pre early post : List Place} (acc : calls q h a pre (early ++ post) = some h') :
      ∃ b, Called b ∧ stripExpr (.withDrops a pre early post) = stripExpr b ∧
        ((.withDrops a pre early post = b ∧ calls q h b [] [] = some h') ∨
          ∃ pre' early' post', .withDrops a pre early post = Expr.withDrops b pre' early' post' ∧ calls q h b pre' (early' ++ post') = some h') :=
    ⟨a, calls_called acc, ends_strip, .inr ⟨_, _, _, rfl, acc⟩⟩
  cases shape acc with
  | bare b =>
    cases b with
    | call => exact one (by simpa only [expr, calls] using acc)
    | method => exact one (by simpa only [expr, calls] using acc)
    | _ => simp [stripExpr, isCall] at is
  | ends b =>
    cases b with
    | call => exact two (by simpa only [expr, calls] using acc)
    | method => exact two (by simpa only [expr, calls] using acc)
    | _ => simp [stripExpr, isCall] at is
  | twice => simp [stripExpr, isCall] at is

theorem Known.strip {p : Place} (is : Known p) : Known (stripPlace p) := by
  cases is with
  | var => rw [stripPlace]; constructor
  | elem => rw [stripPlace, stripPlace]; constructor
  | field => rw [stripPlace]; constructor

theorem Bare.strip {e : Expr} (b : Bare e) : Bare (stripExpr e) := by
  cases b with
  | place is => rw [stripExpr]; exact .place is.strip
  | unary c => rw [stripExpr]; exact .unary c
  | method => rw [stripExpr, stripPlace]; constructor
  | _ => rw [stripExpr]; constructor

omit [NoCopies q] in
theorem strip_bare {e : Expr} (acc : expr q h e = some h') : Bare (stripExpr e) := by
  cases shape acc with
  | bare b => exact b.strip
  | ends b => rw [ends_strip]; exact b.strip
  | twice is => rw [ends_strip, ends_strip]; exact (Bare.place is).strip

/-- The value of an expression as a result. -/
theorem Sim.asValue {x : EvalM Value} {y : Nat → EvalM Value} (sim : Sim t T x y s S (ValQ h h' env s S)) :
    Sim t T (do Pure.pure (Result.value (← x))) y s S (ResQ h h' env s S) := by
  refine sim.thenLeft fun v w s' S' g ⟨e, f, m⟩ => .pure ⟨g, ?_⟩
  subst e; exact ⟨rfl, f, m⟩

/-- A place with ends around it, by the evaluator of results. -/
theorem endsBody {k : Nat} (E : ∀ m ≤ k, ExprOk q m) {p : Place} {pre early post : List Place} (d st : Bool)
    (acc : expr q h (.withDrops (.place p) pre early post) = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    ∃ X, evalResult q (k + 1) env (.withDrops (.place p) pre early post) d st = nested 1 X ∧
      Sim t T X (fun N => placeResult (stripProgram q) N env (stripPlace p)) s S (SpotEnds (q := q) p d h h' env s S) := by
  obtain ⟨_, _, _, -, -, -, -, -, same⟩ := place_ends acc
  refine ⟨_, by simp only [evalResult, same]; rfl, ?_⟩
  have := simEnds (t := t) (T := T) (fun m hm => E m (Nat.le_of_lt hm)) acc g sc k (evaluators q k env) d
  simp only [evalReleased, explicitBuiltinCopy, Expr.asTransfer, bind_assoc, pure_bind] at this ⊢
  exact this

theorem endsResult {n : Nat} (E : ∀ m < n, ExprOk q m) {p : Place} {pre early post : List Place} (d st : Bool)
    (acc : expr q h (.withDrops (.place p) pre early post) = some h') (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalResult q n env (.withDrops (.place p) pre early post) d st)
      (fun N => placeResult (stripProgram q) N env (stripPlace p)) s S (SpotEnds (q := q) p d h h' env s S) := by
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    obtain ⟨X, eq, sim⟩ := endsBody (t := t) (T := T) (fun m hm => E m (Nat.lt_succ_of_le hm)) d st acc g sc
    rw [eq]
    exact sim.leftNested 1

/-- What the evaluator of results does with an expression that is no call. -/
theorem resultBody {k : Nat} (E : ∀ m ≤ k, ExprOk q m) (L : LogicOk q k) {e : Expr} (d st st' : Bool)
    (used : d = true → ∀ p, stripExpr e ≠ .place p) (acc : expr q h e = some h') (nc : isCall (stripExpr e) = false) (g : Good s S) (sc : Scope s.store S.store h env) :
    ∃ X, evalResult q (k + 1) env e d st = nested 1 X ∧
      Sim t T X (fun N => evalExpr (stripProgram q) N env (stripExpr e) st') s S (ResQ h h' env s S) := by
  have E' : ExprOk q k := E k (Nat.le_refl _)
  have plain {a : Expr} {pre early post : List Place} (acc : (expr q h a >>= drops (pre ++ early ++ post)) = some h') :
      Sim t T (do let v ← evalExpr q k env a st; dropAll q k env (pre ++ early ++ post); Pure.pure (Result.value v))
        (fun N => evalExpr (stripProgram q) N env (stripExpr (.withDrops a pre early post)) st') s S (ResQ h h' env s S) := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
    obtain ⟨g', acc, ds⟩ := acc
    rw [ends_strip]
    exact (E' st st' acc g sc).ends ds
  cases shape acc with
  | bare b =>
    cases b with
    | call | method => simp [stripExpr, isCall] at nc
    | _ =>
      refine ⟨_, by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]; rfl, ?_⟩
      exact (E' st st' acc g sc).asValue
  | twice is =>
    obtain ⟨g', full, acc, ds⟩ := place_twice is acc
    have outer {pre early post : List Place} := twice_explicit (pre := pre) (early := early) (post := post) acc
    obtain ⟨_, _, _, -, -, -, -, -, same⟩ := place_ends acc
    refine ⟨_, ?_, plain (by rw [acc]; exact ds)⟩
    rcases full with e | e | e | rfl | e
    all_goals try obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil e
    all_goals
      simp only [evalResult, outer, same]
      rfl
  | @ends a pre early post b =>
    cases b with
    | call | method => simp [stripExpr, isCall] at nc
    | place is =>
      have : d = false := by
        cases d with
        | false => rfl
        | true => exact absurd (by rw [ends_strip, stripExpr]) (used rfl _)
      subst this
      obtain ⟨X, eq, sim⟩ := endsBody (t := t) (T := T) E false st acc g sc
      refine ⟨X, eq, ?_⟩
      rw [ends_strip, stripExpr]
      exact (SpotEnds.read sim).placeRight st'
    | @binary op a b =>
      by_cases con : (op == .and || op == .or) = true
      · simp only [expr, con, ite_true] at acc
        refine ⟨_, by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?, con, ite_true]; rfl, ?_⟩
        refine Sim.succ ?_
        rw [ends_strip, stripExpr]
        have right (N : Nat) : evalExpr (stripProgram q) (N + 1) env (.binary op (stripExpr a) (stripExpr b)) st' =
            nested 1 (evalLogic (stripProgram q) N env (op == .or) (stripExpr a) (stripExpr b) [] []) := by
          cases op <;> first | (exact absurd con (by decide)) | simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer] <;> rfl
        simp only [right]
        exact ((L con acc g sc).rightNested 1).asValue
      · have con' : (op == .and || op == .or) = false := by simpa using con
        have acc' : (expr q h (.binary op a b) >>= drops (pre ++ early ++ post)) = some h' := by
          simp only [expr, con', Bool.false_eq_true, ite_false] at acc ⊢
          rw [← acc]
          simp only [Option.bind_eq_bind, Option.bind_assoc]
          congr 1; funext x; congr 1; funext y
          split <;> rfl
        exact ⟨_, by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?, con]; rfl, plain acc'⟩
    | _ =>
      refine ⟨_, by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer, Expr.takenReceiver?]; rfl, plain ?_⟩
      rw [← acc, expr.eq_def q h (.withDrops ..)]

/-- The results of an expression, from those below. -/
theorem resultStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m) (L : LogicOk q n) (C : CallOk q n) : ResultOk q (n + 1) := by
  intro env h h' e s S t T d D st st' used acc g sc
  refine Sim.succ ?_
  by_cases nc : isCall (stripExpr e) = false
  · obtain ⟨X, eq, body⟩ := resultBody E L d st st' used acc nc g sc (t := t) (T := T)
    have right (N : Nat) : evalResult (stripProgram q) (N + 1) env (stripExpr e) D st' =
        nested 1 (do Pure.pure (Result.value (← evalExpr (stripProgram q) N env (stripExpr e) st'))) := by
      have b := strip_bare acc
      generalize stripExpr e = e' at b nc ⊢
      cases b with
      | call | method => cases nc
      | _ => simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]
    rw [eq]; simp only [right]
    refine .leftNested 1 ((Sim.rightNested 1 ?_))
    have : Sim t T (X >>= Pure.pure) _ s S _ := (body).bind (Q' := DropQ d D h h' env s S) fun r w s' S' g ⟨e, f, m⟩ =>
      .pure g ⟨w, w, w, e, rfl, .same f, .same f, f, m⟩
    simpa using this
  · obtain ⟨a, is, strip, way⟩ := call_shape acc (by simpa using nc)
    have direct {prog : Program} {a : Expr} (is : Called a) (N : Nat) (d st : Bool) :
        evalResult prog (N + 1) env a d st = nested 1 (evalCall prog N env a [] [] [] d) := by
      simp only [evalResult, is.explicit]
      cases is <;> rfl
    rw [strip]
    simp only [direct is.strip]
    rcases way with ⟨rfl, k⟩ | ⟨pre, early, post, rfl, k⟩
    · rw [direct is]
      exact (C (early := []) d D k g sc).nested 1 1
    · have left : evalResult q (n + 1) env (.withDrops a pre early post) d st = nested 1 (evalCall q n env a pre early post d) := by
        have same := is.explicit q env
        cases is <;> (simp only [evalResult, calls_explicit k, same]; try rfl)
      rw [left]
      exact (C d D k g sc).nested 1 1

end MojoGrimoire.Soundness.Ended
