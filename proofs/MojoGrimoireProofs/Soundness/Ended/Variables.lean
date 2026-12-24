import MojoGrimoireProofs.Soundness.Ended.Arguments

/-!
A variable that is read with ends around it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program} [NoCopies prog]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- What an error releases has no effect on another ending. -/
theorem run_framed (i : Bool) {x : EvalM α} {a : EvalM Unit} {m M : Machine} {r : Except Signal α} (h : x.run m = (r, M))
    (no : ∀ w, r ≠ .error (.raised w)) : ((if i then id else Interp.releasing a) x).run m = (r, M) := by
  cases i
  · cases r with
    | ok a => exact releasing_ok h
    | error e => exact releasing_error h fun w e => no w (by rw [e])
  · exact h

/-- What an error releases of what each run made so far. -/
theorem Sim.framed {x : EvalM α} {y : Nat → EvalM β} (i j : Bool) {a : EvalM Unit} {b : Nat → EvalM Unit} (h : Sim t T x y s S Q R) :
    Sim t T ((if i then id else Interp.releasing a) x) (fun N => (if j then id else Interp.releasing (b N)) (y N)) s S Q R := by
  intro d
  obtain ⟨K, h⟩ := h d
  refine ⟨K, ?_⟩
  generalize e : x.run (s.at t d) = p at h
  cases h with
  | fuel => rw [run_framed i e (by simp)]; exact .fuel
  | stuck h =>
    refine .stuck fun N D hN hD => ?_
    obtain ⟨w, M, e⟩ := h N D hN hD
    exact ⟨w, M, run_framed j e (by simp)⟩
  | ok g q h => rw [run_framed i e (by simp)]; exact .ok g q fun N D hN hD => run_framed j (h N D hN hD) (by simp)
  | returned g q h =>
    rw [run_framed i e (by simp)]
    refine .returned g q fun N D hN hD => ?_
    obtain ⟨D', e⟩ := h N D hN hD
    exact ⟨D', run_framed j e (by simp)⟩
  | @hard e' m k h =>
    have no {γ : Type} : ∀ w, (.error e' : Except Signal γ) ≠ .error (.raised w) := fun w e => by cases e; exact k.elim
    rw [run_framed i e no]
    refine .hard k fun N D hN hD => ?_
    obtain ⟨M, e, rest⟩ := h N D hN hD
    exact ⟨M, run_framed j e no, rest⟩

theorem Sim.releasing {x : EvalM α} {y : Nat → EvalM β} {a : EvalM Unit} {b : Nat → EvalM Unit} (h : Sim t T x y s S Q R) :
    Sim t T (releasing a x) (fun N => releasing (b N) (y N)) s S Q R := h.framed false false

/-- The place of the variable `x` in both runs, and the value there. -/
structure At1 (S : Array Value) (env : Env) (x : Name) (b : Binding) (v : Value) : Prop where
  look : env.lookup x = some b
  path : b.ref.path = []
  flat : Flat v
  cell : S[b.ref.loc]? = some v

theorem Scope.at1 {s S : Array Value} (sc : Scope s S h env) {x : Name} (k : h.lookup x = some true) :
    ∃ b v, At1 S env x b v ∧ s[b.ref.loc]? = some v := by
  obtain ⟨b, look, path, -, -, hc, -⟩ := sc.lookup k
  obtain ⟨v, f, a, a'⟩ := sc.same _ (hc rfl)
  exact ⟨b, v, ⟨look, path, f, a'⟩, a⟩

theorem set_true {x y : Name} : ∀ {h : Held}, (Ended.set y false h).lookup x = some true → h.lookup x = some true
  | [], e => by simp [Ended.set] at e
  | (z, d) :: h, e => by
    simp only [Ended.set] at e
    split at e
    · simp only [List.lookup_cons] at e ⊢
      split at e
      · cases e
      · exact e
    · simp only [List.lookup_cons] at e ⊢
      split at e
      · exact e
      · exact set_true e

theorem drops_true {x : Name} : ∀ {ps : List Place} {h g : Held}, drops ps h = some g → g.lookup x = some true →
    h.lookup x = some true
  | [], h, g, k, e => by cases k; exact e
  | p :: ps, h, g, k, e => by
    simp only [drops, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨h₁, k, k'⟩ := k
    have e := drops_true k' e
    cases p with
    | var y =>
      simp only [Ended.drop, Option.map_eq_some_iff] at k
      obtain ⟨h₂, k, rfl⟩ := k
      obtain ⟨rfl, -⟩ := read_some k
      exact set_true e
    | _ => simp [Ended.drop] at k

/-- A variable that the explicit run reads, with ends around the read. -/
theorem ownEnds (sc : Scope s.store S.store h env) {x : Name} {pre post : List Place}
    (k : (drops pre h >>= Ended.read x >>= drops post) = some h') {b : Binding} (at1 : At1 S.store env x b v) (n m : Nat)
    (ev : Evaluators) :
    Own t (do
      let r ← placeResult prog n env (.var x)
      dropAll prog m env pre
      let v ← (do copied prog m ev (← r.read) : EvalM Value)
      dropAll prog m env post
      Pure.pure (Result.value v)) s fun w s' => w = .value v ∧ Fewer h h' env S.store s.store s'.store := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨g, ⟨g₀, k, k'⟩, k''⟩ := k
  obtain ⟨rfl, held'⟩ := read_some k'
  refine (ownPlaceResult at1.look n).and fun r st eq => ?_
  obtain ⟨rfl, eq⟩ := eq
  have eq : st = s.store := congrArg St.store eq
  subst eq
  refine ((ownDropAll sc k m)).and fun _ st f => ?_
  obtain ⟨b', v', at', cell⟩ := f.scope.at1 held'
  have := at'.look.symm.trans at1.look
  cases this
  have := at'.cell.symm.trans at1.cell
  cases this
  have one : Own t (do copied prog m ev (← readRef b.ref) : EvalM Value) { s with store := st } fun w s' =>
      w = v ∧ s' = { s with store := st } := by
    refine (detRead (S := { s with store := st }) at1.path cell at1.flat true).own.and fun w st' eq => ?_
    obtain ⟨rfl, eq⟩ := eq
    simp only [at1.flat.copied]
    exact .pure ⟨rfl, eq⟩
  · refine one.and fun w st' eq => ?_
    obtain ⟨rfl, eq⟩ := eq
    have eq : st' = st := congrArg St.store eq
    subst eq
    refine ((ownDropAll (s := { s with store := st' }) f.scope k'' m)).and fun _ st'' f' => ?_
    exact .pure ⟨rfl, f.trans f'⟩

/-- The other run reads the variable. -/
theorem detVar {x : Name} {b : Binding} (at1 : At1 S.store env x b v) (st : Bool) :
    Det T (fun n => evalExpr prog n env (.place (.var x)) st) S v S := by
  refine Det.succ ?_
  simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
  refine Det.nested 1 ((detPlaceResult at1.look).bind
    ((detRead at1.path at1.cell at1.flat true).det.bind ?_))
  simp only [at1.flat.copied]
  exact .pure

/-- What an expression of two runs gives: the same value, with no parts. -/
abbrev ValQ (h h' : Held) (env : Env) (s S : St) : Post Value Value := fun v w s' S' =>
  v = w ∧ Flat v ∧ Moves h h' env s.store S.store s'.store S'.store

@[inherit_doc ValQ]
abbrev ResQ (h h' : Held) (env : Env) (s S : St) : Post Result Value := fun r w s' S' =>
  r = .value w ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store

@[inherit_doc ValQ]
abbrev RessQ (h h' : Held) (env : Env) (s S : St) : Post Result Result := fun r r' s' S' =>
  ∃ w, r = .value w ∧ r' = .value w ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store

/-- What an operand gives. -/
abbrev OpQ (l : Option Late) (h h' : Held) (env : Env) (s S : St) : Post Operand Operand := fun o O s' S' =>
  Pair S'.store h' env l o O ∧ Moves h h' env s.store S.store s'.store S'.store

/-- What the check accepts of a value that the explicit run reads from a variable with ends around it. -/
theorem expr_ends {p : Program} {x : Name} {pre early post : List Place}
    (k : expr p h (.withDrops (.place (.var x)) pre early post) = some h') :
    (Expr.withDrops (.place (.var x)) pre early post).movedVar? = none ∧
      (drops pre h >>= Ended.read x >>= drops (early ++ post)) = some h' := by
  rw [expr] at k
  split at k
  · cases k
  · rename_i no
    exact ⟨by simpa using no, k⟩

theorem ends_transfer {x : Name} {pre early post : List Place}
    (k : (Expr.withDrops (.place (.var x)) pre early post).movedVar? = none) (prog : Program) (env : Env) :
    explicitBuiltinCopy prog env (.withDrops (.place (.var x)) pre early post) = .withDrops (.place (.var x)) pre early post := by
  simp only [explicitBuiltinCopy]
  unfold Expr.asTransfer
  split
  · rename_i y e
    simp only [Expr.withDrops.injEq, Expr.place.injEq, Place.var.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp only [Expr.movedVar?] at k
    split at k <;> simp_all
  · rename_i e
    simp only [Expr.withDrops.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp [Expr.takenReceiver?]
  · rfl

theorem ends_read {p : Program} {x : Name} {pre early post : List Place}
    (k : expr p h (.withDrops (.place (.var x)) pre early post) = some h') : h.lookup x = some true := by
  have k := (expr_ends k).2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨g, ⟨g₀, k, k'⟩, k''⟩ := k
  obtain ⟨rfl, held'⟩ := read_some k'
  exact drops_true k held'

theorem ownVarBody {p : Program} (sc : Scope s.store S.store h env) {x : Name} {pre early post : List Place}
    (k : expr p h (.withDrops (.place (.var x)) pre early post) = some h') {b : Binding} (at1 : At1 S.store env x b v)
    (n : Nat) (d st : Bool) : ∃ X, evalResult prog (n + 1) env (.withDrops (.place (.var x)) pre early post) d st = nested 1 X ∧
      Own t X s fun w s' => w = .value v ∧ Fewer h h' env S.store s.store s'.store := by
  obtain ⟨m, k⟩ := expr_ends k
  refine ⟨_, by simp only [evalResult, ends_transfer m]; rfl, ?_⟩
  have := ownEnds (prog := prog) (t := t) sc k at1 n n (evaluators prog n env)
  simpa [evalReleased, explicitBuiltinCopy, Expr.asTransfer] using this

theorem ownVarEnds {p : Program} (sc : Scope s.store S.store h env) {x : Name} {pre early post : List Place}
    (k : expr p h (.withDrops (.place (.var x)) pre early post) = some h') {b : Binding} (at1 : At1 S.store env x b v)
    (n : Nat) (d st : Bool) : Own t (evalResult prog n env (.withDrops (.place (.var x)) pre early post) d st) s
      fun w s' => w = .value v ∧ Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
  obtain ⟨X, e, own⟩ := ownVarBody (prog := prog) (t := t) sc k at1 n d st
  rw [e]
  exact Own.nested 1 own

end MojoGrimoire.Soundness.Ended
