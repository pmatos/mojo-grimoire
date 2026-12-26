import MojoGrimoireProofs.Soundness.Ended.FunctionStep

/-!
The memory after a declaration and after an assignment.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-! # Declarations and assignments -/

theorem Moves.ended (m : Moves h h' env s.store S.store s'.store S'.store) (sc : Scope s.store S.store h env) (i : In κ env)
    (f : Frame κ s.store S.store) : Left κ (some h') env s.store S.store env env s' S' :=
  ⟨h', rfl, rfl, ⟨[], rfl⟩, m.scope, i, m.frame sc i f, .of m.grown m.grown'⟩

/-- The variables once a declaration adds one. -/
theorem declared_left (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) {x : Name}
    (hx : x ≠ "$frame") {v V : Value} (t : Ty) (flat : ∀ sn, t ≠ .struct sn) {c : Slot} (bare : c.parts = none) (ty : c.list = true → ∃ u, t = .list u) (same : c.full = true → v = V ∧ Kept v)
    (loose : isStruct v = false ∧ isStruct V = false) {k K : Array Value} (le : Both κ k K s.store S.store) :
    Left κ (some ((x, c) :: h)) env k K ((x, ⟨⟨s.store.size, []⟩, true, t, false, none⟩) :: env)
      ((x, ⟨⟨S.store.size, []⟩, true, t, false, none⟩) :: env) { s with store := s.store.push v } { S with store := S.store.push V } := by
  have old : ∀ l, l < s.store.size → (s.store.push v)[l]? = s.store[l]? := push_get.1
  have old' : ∀ l, l < S.store.size → (S.store.push V)[l]? = S.store[l]? := push_get.1
  have own (r : Ref) : lent ⟨r, true, t, false, none⟩ = false := by
    unfold lent
    split
    · rename_i e; exact absurd e (flat _)
    · rfl
  refine ⟨_, rfl, by rw [g.size], ⟨[_], rfl⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, le.trans (.of .push .push)⟩
  · refine .var hx rfl rfl ty ⟨bare, own _⟩ ⟨⟨v, by simp, loose.1⟩, V, by simp [g.size], loose.2⟩ (fun e => ?_)
      (fun mem => Nat.lt_irrefl _ (sc.lt _ mem)) (sc.keep .push .push fun l hl => ?_)
    · obtain ⟨rfl, fl⟩ := same e
      exact ⟨v, fl, by simp, by simp [g.size]⟩
    · obtain ⟨w, fl, a, a'⟩ := sc.same l hl
      have lt := sc.lt l (held_sub sc l hl)
      exact ⟨w, fl, (old l lt).trans a, (old' l (g.size ▸ lt)).trans a'⟩
  · intro l hl
    rw [cells_cons hx (own _), List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact .inr f.size
    · exact i.cells l hl
  · rintro l ⟨p, hp, o, e⟩
    cases hp with
    | head => subst e; exact f.size
    | tail _ hp => exact i.owned l ⟨p, hp, o, e⟩
  · obtain ⟨ext, e⟩ := i.under
    exact ⟨_ :: ext, by rw [e]; rfl⟩
  · exact List.forall_mem_cons.mpr ⟨nofun, i.mine⟩
  · exact List.forall_mem_cons.mpr ⟨fun _ is => (by rw [own] at is; cases is), i.others⟩
  · exact List.pairwise_cons.mpr ⟨fun _ _ out => (by cases out.1), i.once⟩
  · exact f.next i .push .push (fun l lt _ => old l lt) fun l lt _ => old' l lt

omit [NoCopies prog] in
theorem Flat.ownEnd (h : Flat v) (n : Nat) : Own t ((evaluators prog n env).destroy v) s fun _ s' => s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n => exact h.ownDestroy prog n

omit [NoCopies prog] in
theorem Flat.detEnd (h : Flat v) : Det T (fun n => (evaluators prog n env).destroy v) S () S := Det.succ (h.detDestroy prog)

/-- What an assignment to the place `p` does once it has its value. -/
abbrev putIn (prog : Program) (n : Nat) (env : Env) (p : Place) (e : Expr) (v : Value) (r : Ref) : EvalM Unit :=
  storeMoved prog n (evaluators prog n env) env p e v r

theorem ownPutIn {r : Ref} (path : r.path = []) {w : Value} (cell : s.store[r.loc]? = some w) (pw : Plain w) (f :
    Flat v) (n : Nat) (p : Place) (e : Expr) :
    Own t (putIn prog n env p e v r) s fun _ s' => ∃ v', v' = v.narrow ∧ Stored s.store s'.store r.loc v' := by
  unfold putIn storeMoved
  refine (detInspect path cell).own.and fun a st eq => ?_
  obtain ⟨rfl, eq⟩ := eq
  cases (congrArg St.store eq : st = s.store)
  refine (detWrite path cell v.narrow).own.and fun _ st eq => ?_
  obtain ⟨-, eq⟩ := eq
  cases (congrArg St.store eq : st = _)
  have one : Stored s.store (s.store.set! r.loc v.narrow) r.loc v.narrow := stored_set cell
  have last (c : Bool) : Own t (if c = true then do writeRef r (← moved prog n (evaluators prog n env) (Interp.placeTy prog env p)
      (← take r)) else Pure.pure () : EvalM Unit)
      { s with store := s.store.set! r.loc v.narrow } fun _ s' => ∃ v', v' = v.narrow ∧ Stored s.store s'.store r.loc v' := by
    split
    · refine (detTake (S := { s with store := s.store.set! r.loc v.narrow }) path one.new f.narrow).own.and fun a st eq => ?_
      obtain ⟨rfl, eq⟩ := eq
      cases (congrArg St.store eq : st = _)
      rw [moved_still]
      simp only [pure_bind]
      have two : Stored (s.store.set! r.loc v.narrow) ((s.store.set! r.loc v.narrow).set! r.loc .uninit) r.loc .uninit := stored_set one.new
      refine ((detWrite (S := { s with store :=
        (s.store.set! r.loc v.narrow).set! r.loc .uninit }) path two.new v.narrow).own).weaken fun _ s' eq => ?_
      obtain ⟨-, eq⟩ := eq
      exact ⟨_, rfl, by rw [congrArg St.store eq]; exact (one.again two).again (stored_set two.new)⟩
    · exact .pure ⟨_, rfl, one⟩
  refine (sureKeeps pw.other r).own.and fun _ st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  simp only [Bool.or_false]
  cases emp : a.empty with
  | true =>
    simp only [ite_true]
    exact last _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have fw : Flat a := by
      rcases pw with rfl | h
      · cases emp
      · exact h
    refine (fw.ownEnd n).and fun _ st eq => ?_
    cases (congrArg St.store eq : st = _)
    exact last _

theorem detPutIn {r : Ref} (path : r.path = []) {w : Value} (cell : S.store[r.loc]? = some w) (pw : Plain w)
    (f : Flat v) (p : Place) (e : Expr) :
    ∃ st, Det T (fun n => putIn prog n env p e v r) S () { S with store := st } ∧ Stored S.store st r.loc v.narrow := by
  unfold putIn storeMoved
  have one : Stored S.store (S.store.set! r.loc v.narrow) r.loc v.narrow := stored_set cell
  have last (c : Bool) : ∃ st, Det T (fun n => if c = true then do writeRef r (← moved prog n (evaluators prog n env) (Interp.placeTy prog env p)
      (← take r)) else Pure.pure () : Nat → EvalM Unit)
      { S with store := S.store.set! r.loc v.narrow } () { S with store := st } ∧ Stored S.store st r.loc v.narrow := by
    split
    · have two : Stored (S.store.set! r.loc v.narrow) ((S.store.set! r.loc v.narrow).set! r.loc .uninit) r.loc .uninit := stored_set one.new
      refine ⟨_, (detTake (S := { S with store := S.store.set! r.loc v.narrow }) path one.new f.narrow).det.bind ?_,
        (one.again two).again (stored_set (v := v.narrow) two.new)⟩
      simp only [moved_still, pure_bind]
      exact (detWrite (S := { S with store := (S.store.set! r.loc v.narrow).set! r.loc .uninit }) path two.new v.narrow).det
    · exact ⟨_, .pure, one⟩
  obtain ⟨st, d, p⟩ := last (ownsInits prog false && e.silent?.isNone && !e.isBuiltIn && (takesValue e || !w.empty || !isNextElement p e && (heldAtTop p (refersAtTop prog (Interp.placeTy prog env) e) e ||
    !refersAtTop prog (Interp.placeTy prog env) e && raisesAtTop prog (Interp.placeTy prog env) e)) &&
    !(refersAtTop prog (Interp.placeTy prog env) e && (Interp.placeTy prog env p).any (bitCopied prog)))
  refine ⟨st, (detInspect path cell).det.bind ((detWrite path cell v.narrow).det.bind ((sureKeeps pw.other r).det.bind ?_)), p⟩
  simp only [Bool.or_false]
  cases emp : w.empty with
  | true =>
    simp only [ite_true]
    rw [emp] at d
    exact d
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [emp] at d
    have fw : Flat w := by
      rcases pw with rfl | h
      · cases emp
      · exact h
    exact fw.detEnd.bind d

/-- What `p = p` does with the place `p` of the type `u` once it has found it. -/
def backIn (prog : Program) (n : Nat) (ev : Evaluators) (u : Option Ty) (r : Ref) : EvalM Unit := do
  writeRef r (← moved prog n ev u (← moved prog n ev u (← take r)))

omit [NoCopies prog] in
theorem storeSelf_eq (n : Nat) (p : Place) : storeSelf prog (n + 1) (evaluators prog (n + 1) env) env p = (do
    let r ← placeRef prog n env p
    backIn prog (n + 1) (evaluators prog (n + 1) env) (Interp.placeTy prog env p) r) := rfl

/-- An assignment of a variable to itself takes its value out and puts it back. -/
theorem ownSelf {r : Ref} (path : r.path = []) (cell : s.store[r.loc]? = some v) (f : Flat v) (n : Nat) (ev : Evaluators) (u : Option Ty) :
    Own t (backIn prog n ev u r) s fun _ s' => Stored s.store s'.store r.loc v := by
  unfold backIn
  refine (detTake path cell f).own.and fun a st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  simp only [moved_still, pure_bind]
  have out : Stored s.store (s.store.set! r.loc .uninit) r.loc .uninit := stored_set cell
  refine (detWrite (S := { s with store := s.store.set! r.loc .uninit }) path out.new a).own.weaken fun _ s' ⟨_, e⟩ => ?_
  rw [congrArg St.store e]
  exact out.again (stored_set out.new)

theorem detSelf {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (f : Flat v)
    (m : Nat → Nat) (ev : Nat → Evaluators) (u : Option Ty) :
    ∃ st, Det T (fun n => backIn prog (m n) (ev n) u r) S () { S with store := st } ∧ Stored S.store st r.loc v := by
  have out : Stored S.store (S.store.set! r.loc .uninit) r.loc .uninit := stored_set cell
  refine ⟨_, ?_, out.again (stored_set (v := v) out.new)⟩
  unfold backIn
  refine (detTake path cell f).det.bind ?_
  simp only [moved_still, pure_bind]
  exact (detWrite (S := { S with store := S.store.set! r.loc .uninit }) path out.new v).det

end MojoGrimoire.Soundness.Ended
