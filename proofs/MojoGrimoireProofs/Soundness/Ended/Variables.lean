import MojoGrimoireProofs.Soundness.Ended.LateReads
import MojoGrimoireProofs.Soundness.Runs

/-!
A variable that is read with ends around it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {prog : Program} [NoCopies prog]
  {α β γ δ : Type} {Q : Post α β} {R : RetPost}

/-- What an error releases has no effect on another ending. -/
theorem run_framed (i : Bool) {x : EvalM α} {a : EvalM Unit} {m M : Machine} {r : Except Signal α} (h : x.solo m = (r, M))
    (no : ∀ w u, r ≠ .error (.raised w u)) : ((if i then id else Interp.releasing a) x).solo m = (r, M) := by
  cases i
  · cases r with
    | ok a => exact releasing_ok h
    | error e => exact releasing_error h fun w u e => no w u (by rw [e])
  · exact h

/-- The type of the errors that a function raises has no effect on another ending. -/
theorem run_leaving {prog : Program} {fd : FunDecl} {call : FunDecl → List Arg → EvalM Result} {x : EvalM α} {m M : Machine}
    {r : Except Signal α} (h : x.solo m = (r, M)) (no : ∀ w u, r ≠ .error (.raised w u)) :
    (leavingAs prog fd call x).solo m = (r, M) := by
  unfold leavingAs
  rw [runReadBind]
  change (tryCatch x _ : EvalM α).solo m = _
  rw [runTryCatch, h]
  case exits => exact fun _ => rfl
  cases r with
  | ok a => rfl
  | error e =>
    cases e with
    | raised w u => exact (no w u rfl).elim
    | _ => rfl

/-- What only acts on an error of the program may stand around each run. -/
theorem Sim.through {x : EvalM α} {y : Nat → EvalM β} {f : EvalM α → EvalM α} {g : Nat → EvalM β → EvalM β}
    (hf : ∀ {m r M}, x.solo m = (r, M) → (∀ w u, r ≠ .error (.raised w u)) → (f x).solo m = (r, M))
    (hg : ∀ {N m r M}, (y N).solo m = (r, M) → (∀ w u, r ≠ .error (.raised w u)) → (g N (y N)).solo m = (r, M))
    (h : Sim t T x y s S Q R) : Sim t T (f x) (fun N => g N (y N)) s S Q R := by
  intro d
  obtain ⟨K, h⟩ := h d
  refine ⟨K, ?_⟩
  generalize e : x.solo (s.at t d) = p at h
  cases h with
  | fuel => rw [hf e (by simp)]; exact .fuel
  | stuck h =>
    refine .stuck fun N D hN hD => ?_
    obtain ⟨w, M, e⟩ := h N D hN hD
    exact ⟨w, M, hg e (by simp)⟩
  | ok g q h => rw [hf e (by simp)]; exact .ok g q fun N D hN hD => hg (h N D hN hD) (by simp)
  | returned g q h =>
    rw [hf e (by simp)]
    refine .returned g q fun N D hN hD => ?_
    obtain ⟨D', e⟩ := h N D hN hD
    exact ⟨D', hg e (by simp)⟩
  | @hard e' m k h =>
    have no {γ : Type} : ∀ w u, (.error e' : Except Signal γ) ≠ .error (.raised w u) := fun w u e => by cases e; exact k.elim
    rw [hf e no]
    refine .hard k fun N D hN hD => ?_
    obtain ⟨M, e, rest⟩ := h N D hN hD
    exact ⟨M, hg e no, rest⟩

/-- What ends as each run does, unless that run raises, may stand for it. -/
theorem Sim.unraised {x x' : EvalM α} {y y' : Nat → EvalM β} (h : Sim t T x y s S Q R) (left : Unraised x x')
    (right : ∀ N, Unraised (y N) (y' N)) : Sim t T x' y' s S Q R :=
  h.through (f := fun _ => x') (g := fun N _ => y' N) (left · ·) (right _ · ·)

/-- What an error releases of what each run made so far. -/
theorem Sim.framed {x : EvalM α} {y : Nat → EvalM β} (i j : Bool) {a : EvalM Unit} {b : Nat → EvalM Unit} (h : Sim t T x y s S Q R) :
    Sim t T ((if i then id else Interp.releasing a) x) (fun N => (if j then id else Interp.releasing (b N)) (y N)) s S Q R :=
  h.through (g := fun N => if j then id else Interp.releasing (b N)) (run_framed i) (run_framed j)

/-- The body of a function, whose errors leave as those it raises. -/
theorem Sim.leaving {x : EvalM α} {y : Nat → EvalM β} {p p' : Program} {fd fd' : FunDecl} {c : FunDecl → List Arg → EvalM Result}
    {c' : Nat → FunDecl → List Arg → EvalM Result} (h : Sim t T x y s S Q R) :
    Sim t T (leavingAs p fd c x) (fun N => leavingAs p' fd' (c' N) (y N)) s S Q R :=
  h.through (g := fun N => leavingAs p' fd' (c' N)) run_leaving run_leaving

theorem Sim.releasing {x : EvalM α} {y : Nat → EvalM β} {a : EvalM Unit} {b : Nat → EvalM Unit} (h : Sim t T x y s S Q R) :
    Sim t T (releasing a x) (fun N => releasing (b N) (y N)) s S Q R := h.framed false false

/-- The place of the variable `x` in both runs, and the value there. -/
structure At1 (S : Array Value) (env : Env) (x : Name) (b : Binding) (v : Value) : Prop where
  look : env.lookup x = some b
  path : b.ref.path = []
  kept : Kept v
  cell : S[b.ref.loc]? = some v

theorem At1.flat {S : Array Value} {x : Name} {b : Binding} (a : At1 S env x b v) : Flat v := a.kept.1

theorem Scope.at1 {s S : Array Value} (sc : Scope s S h env) {x : Name} (k : h.full x = some true) :
    ∃ b v, At1 S env x b v ∧ s[b.ref.loc]? = some v := by
  obtain ⟨b, look, path, -, -, hc, -⟩ := sc.lookup k
  obtain ⟨v, f, a, a'⟩ := sc.same _ (hc rfl)
  exact ⟨b, v, ⟨look, path, f, a'⟩, a⟩

/-- Ends in a row are done in turn. -/
theorem drops_append (a b : List Place) (h : Held) : drops (a ++ b) h = (drops a h).bind (drops b) := List.foldlM_append

/-- A variable that the explicit run reads, with ends around the read. -/
theorem ownEnds (sc : Scope s.store S.store h env) {x : Name} {pre early post : List Place}
    (k : (drops pre h >>= Ended.read x >>= drops (early ++ post)) = some h') {b : Binding} (at1 : At1 S.store env x b v) (n m : Nat)
    (ev : Evaluators) :
    Own t (do
      let r ← placeResult prog n env (.var x)
      dropAll prog m env pre
      let v ← (do copied prog m ev (← r.read) : EvalM Value)
      dropAll prog m env early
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
    exact (sureCopied _ _ _ _).own.weaken fun _ _ ⟨e, e'⟩ => ⟨e, e'.trans eq⟩
  · refine one.and fun w st' eq => ?_
    obtain ⟨rfl, eq⟩ := eq
    have eq : st' = st := congrArg St.store eq
    subst eq
    rw [drops_append, Option.bind_eq_some_iff] at k''
    obtain ⟨g₁, first, last⟩ := k''
    refine ((ownDropAll (s := { s with store := st' }) f.scope first m)).and fun _ st₁ f₁ => ?_
    refine ((ownDropAll (s := { s with store := st₁ }) f₁.scope last m)).and fun _ st₂ f₂ => ?_
    exact .pure ⟨rfl, (f.trans f₁).trans f₂⟩

/-- The other run reads the value with no parts that a variable holds. -/
theorem detFlat {x : Name} {b : Binding} (look : env.lookup x = some b) (path : b.ref.path = []) (fl : Flat v)
    (cell : S.store[b.ref.loc]? = some v) (st : Bool) : Det T (fun n => evalExpr prog n env (.place (.var x)) st) S v S := by
  refine Det.succ ?_
  simp only [evalExpr, explicitBuiltinCopy, Expr.asTransfer]
  refine Det.nested 1 ((detPlaceResult look).bind ((detRead path cell fl true).det.bind ?_))
  exact detCopied _ _

/-- The other run reads the variable. -/
theorem detVar {x : Name} {b : Binding} (at1 : At1 S.store env x b v) (st : Bool) :
    Det T (fun n => evalExpr prog n env (.place (.var x)) st) S v S := detFlat at1.look at1.path at1.flat at1.cell st

/-- What an expression of two runs gives: the same value, with no parts. -/
abbrev ValQ (h h' : Held) (env : Env) (s S : St) : Post Value Value := fun v w s' S' =>
  v = w ∧ Flat v ∧ Moves h h' env s.store S.store s'.store S'.store

@[inherit_doc ValQ]
abbrev ResQ (h h' : Held) (env : Env) (s S : St) : Post Result Value := fun r w s' S' =>
  r = .value w ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store

@[inherit_doc ValQ]
abbrev RessQ (h h' : Held) (env : Env) (s S : St) : Post Result Result := fun r r' s' S' =>
  ∃ w, r = .value w ∧ r' = .value w ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store

/-- What is left of the result `w` when it dies at once if `d`: a value with no parts. -/
def Stays (d : Bool) (v w : Value) : Prop := Flat v ∧ (d = false → v = w)

theorem Stays.same {d : Bool} {w : Value} (f : Flat w) : Stays d w w := ⟨f, fun _ => rfl⟩

theorem Stays.dropped {d : Bool} {w : Value} (f : Flat w) : Stays d (if d then .none else w) w := by
  cases d <;> simp [Stays, Flat, f]

/-- A call that may raise gives its result even where nothing reads it. -/
theorem Stays.kept {d b : Bool} {w : Value} (f : Flat w) : Stays d (if d && b then .none else w) w := by
  cases d <;> cases b <;> simp [Stays, Flat, f]

/-- What each run gives where it may drop the result at once: the explicit run if `d`, the other if `D`. -/
abbrev DropQ (d D : Bool) (h h' : Held) (env : Env) (s S : St) : Post Result Result := fun r r' s' S' =>
  ∃ v v' w, r = .value v ∧ r' = .value v' ∧ Stays d v w ∧ Stays D v' w ∧ Flat w ∧ Moves h h' env s.store S.store s'.store S'.store

/-- What an operand gives. -/
abbrev OpQ (l : Option Late) (h h' : Held) (env : Env) (s S : St) : Post Operand Operand := fun o O s' S' =>
  Pair s'.store S'.store h' env l o O ∧ Moves h h' env s.store S.store s'.store S'.store

/-- What the check accepts of a value that the explicit run reads from a variable with ends around it. -/
theorem expr_ends {p : Program} {x : Name} {pre early post : List Place}
    (k : expr p h (.withDrops (.place (.var x)) pre early post) = some h') :
    (Expr.withDrops (.place (.var x)) pre early post).moved? = none ∧
      (drops pre h >>= Ended.read x >>= drops (early ++ post)) = some h' := by
  rw [expr] at k
  split at k
  · cases k
  · rename_i no
    exact ⟨by simpa using no, k⟩

/-- An element is no place that a last use moves. -/
theorem elem_moved (p : Place) (i : Expr) (pre early post : List Place) :
    (Expr.withDrops (.place (.index p i)) pre early post).moved? = none := by
  unfold Expr.moved?
  split
  · rename_i e
    simp only [Expr.withDrops.injEq, Expr.place.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp [Place.samePath]
  · rfl

theorem ends_transfer {p : Place} {pre early post : List Place}
    (k : (Expr.withDrops (.place p) pre early post).moved? = none) (prog : Program) (env : Env) :
    explicitBuiltinCopy prog env (.withDrops (.place p) pre early post) = .withDrops (.place p) pre early post := by
  simp only [explicitBuiltinCopy]
  unfold Expr.asTransfer
  split
  · rename_i y e
    simp only [Expr.withDrops.injEq, Expr.place.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp only [Expr.moved?] at k
    split at k <;> simp_all
  · rename_i e
    simp at e
  · rename_i e
    simp at e
  · rename_i e
    simp only [Expr.withDrops.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp [Expr.takenReceiver?]
  · rfl

theorem ends_read {p : Program} {x : Name} {pre early post : List Place}
    (k : expr p h (.withDrops (.place (.var x)) pre early post) = some h') : h.full x = some true := by
  have k := (expr_ends k).2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨g, ⟨g₀, k, k'⟩, k''⟩ := k
  obtain ⟨rfl, held'⟩ := read_some k'
  exact drops_true k held'

theorem ownVarBody {p : Program} (sc : Scope s.store S.store h env) {x : Name} {pre early post : List Place}
    (k : expr p h (.withDrops (.place (.var x)) pre early post) = some h') {b : Binding} (at1 : At1 S.store env x b v)
    (n : Nat) (st : Bool) : ∃ X, evalResult prog (n + 1) env (.withDrops (.place (.var x)) pre early post) false st = nested 1 X ∧
      Own t X s fun w s' => w = .value v ∧ Fewer h h' env S.store s.store s'.store := by
  obtain ⟨m, k⟩ := expr_ends k
  refine ⟨_, by simp only [evalResult, ends_transfer m]; rfl, ?_⟩
  have := ownEnds (prog := prog) (t := t) sc k at1 n n (evaluators prog n env)
  simpa [evalReleased, explicitBuiltinCopy, Expr.asTransfer] using this

theorem ownVarEnds {p : Program} (sc : Scope s.store S.store h env) {x : Name} {pre early post : List Place}
    (k : expr p h (.withDrops (.place (.var x)) pre early post) = some h') {b : Binding} (at1 : At1 S.store env x b v)
    (n : Nat) (st : Bool) : Own t (evalResult prog n env (.withDrops (.place (.var x)) pre early post) false st) s
      fun w s' => w = .value v ∧ Fewer h h' env S.store s.store s'.store := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
  obtain ⟨X, e, own⟩ := ownVarBody (prog := prog) (t := t) sc k at1 n st
  rw [e]
  exact Own.nested 1 own

end MojoGrimoire.Soundness.Ended
