import MojoGrimoireProofs.Soundness.Ended.FunctionStep

/-!
The memory after a declaration and after an assignment.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-! # Declarations and assignments -/

theorem Moves.ended (m : Moves h h' env s.store S.store s'.store S'.store) (sc : Scope s.store S.store h env) (i : In κ env)
    (f : Frame κ s.store S.store) : Left κ (some h') env s.store.size env env s' S' :=
  ⟨h', rfl, rfl, ⟨[], rfl⟩, m.scope, i, m.frame sc i f, m.size⟩

/-- The variables once a declaration adds one. -/
theorem declared_left (g : Good s S) (sc : Scope s.store S.store h env) (i : In κ env) (f : Frame κ s.store S.store) {x : Name}
    (hx : x ≠ "$frame") {v V : Value} (t : Ty) {c : Bool} (same : c = true → v = V ∧ Flat v) {k : Nat} (le : k ≤ s.store.size) :
    Left κ (some ((x, c) :: h)) env k ((x, ⟨⟨s.store.size, []⟩, true, t, false, none⟩) :: env)
      ((x, ⟨⟨S.store.size, []⟩, true, t, false, none⟩) :: env) { s with store := s.store.push v } { S with store := S.store.push V } := by
  have old : ∀ l, l < s.store.size → (s.store.push v)[l]? = s.store[l]? := push_get.1
  have old' : ∀ l, l < S.store.size → (S.store.push V)[l]? = S.store[l]? := push_get.1
  refine ⟨_, rfl, by rw [g.size], ⟨[_], rfl⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, by simp; omega⟩
  · refine .var hx rfl rfl (by simp) (fun e => ?_) (fun mem => Nat.lt_irrefl _ (sc.lt _ mem)) (sc.keep (by simp) fun l hl => ?_)
    · obtain ⟨rfl, fl⟩ := same e
      exact ⟨v, fl, by simp, by simp [g.size]⟩
    · obtain ⟨w, fl, a, a'⟩ := sc.same l hl
      have lt := sc.lt l (held_sub sc l hl)
      exact ⟨w, fl, (old l lt).trans a, (old' l (g.size ▸ lt)).trans a'⟩
  · intro l hl
    rw [cells_cons hx, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact .inr f.size
    · exact i.cells l hl
  · rintro l ⟨p, hp, o, e⟩
    cases hp with
    | head => subst e; exact f.size
    | tail _ hp => exact i.owned l ⟨p, hp, o, e⟩
  · obtain ⟨ext, e⟩ := i.under
    exact ⟨_ :: ext, by rw [e]; rfl⟩
  · exact f.next i (by simp) (by simp) (fun l lt _ => old l lt) fun l lt _ => old' l lt

/-- The cell `l` holds `v`, and nothing else changed. -/
structure Stored (s s' : Array Value) (l : Nat) (v : Value) : Prop where
  size : s'.size = s.size
  new : s'[l]? = some v
  rest : ∀ k, k ≠ l → s'[k]? = s[k]?

theorem stored_set {s : Array Value} {l : Nat} {w v : Value} (cell : s[l]? = some w) : Stored s (s.set! l v) l v where
  size := by simp
  new := by
    have : l < s.size := by
      rcases Nat.lt_or_ge l s.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at cell; cases cell
    rw [get_set]; simp [this]
  rest k h := by rw [get_set]; simp [h]

theorem Stored.again {s s' s'' : Array Value} {l : Nat} {v w : Value} (a : Stored s s' l v) (b : Stored s' s'' l w) : Stored s s'' l w :=
  ⟨b.size.trans a.size, b.new, fun k h => (b.rest k h).trans (a.rest k h)⟩

theorem Stored.plain {s s' : Array Value} {l : Nat} {v : Value} (a : Stored s s' l v) (p : Plain v) (all : ∀ (k :
    Nat) w, s[k]? = some w → Plain w)
    (k : Nat) (w : Value) (e : s'[k]? = some w) : Plain w := by
  by_cases is : k = l
  · subst is; rw [a.new] at e; cases e; exact p
  · exact all k w (a.rest k is ▸ e)

/-- What an assignment does once it has its value. -/
def putIn (prog : Program) (n : Nat) (env : Env) (e : Expr) (v : Value) (r : Ref) : EvalM Unit := do
  storeInto (destroy prog n) v r
  if takesValue e then writeRef r (← moved prog n (evaluators prog n env) (← take r))

omit [NoCopies prog] in
theorem ownPutIn {r : Ref} (path : r.path = []) {w : Value} (cell : s.store[r.loc]? = some w) (pw : Plain w) (f :
    Flat v) (n : Nat) (e : Expr) :
    Own t (putIn prog n env e v r) s fun _ s' => ∃ v', v' = v.narrow ∧ Stored s.store s'.store r.loc v' := by
  unfold putIn storeInto
  simp only [bind_assoc]
  refine (detInspect path cell).own.and fun a st eq => ?_
  obtain ⟨rfl, eq⟩ := eq
  cases (congrArg St.store eq : st = s.store)
  refine (detWrite path cell v.narrow).own.and fun _ st eq => ?_
  obtain ⟨-, eq⟩ := eq
  cases (congrArg St.store eq : st = _)
  have one : Stored s.store (s.store.set! r.loc v.narrow) r.loc v.narrow := stored_set cell
  have last : Own t (if takesValue e = true then do writeRef r (← moved prog n (evaluators prog n env)
      (← take r)) else Pure.pure () : EvalM Unit)
      { s with store := s.store.set! r.loc v.narrow } fun _ s' => ∃ v', v' = v.narrow ∧ Stored s.store s'.store r.loc v' := by
    split
    · refine (detTake (S := { s with store := s.store.set! r.loc v.narrow }) path one.new f.narrow).own.and fun a st eq => ?_
      obtain ⟨rfl, eq⟩ := eq
      cases (congrArg St.store eq : st = _)
      rw [f.narrow.moved]
      simp only [pure_bind]
      have two : Stored (s.store.set! r.loc v.narrow) ((s.store.set! r.loc v.narrow).set! r.loc .uninit) r.loc .uninit := stored_set one.new
      refine ((detWrite (S := { s with store :=
        (s.store.set! r.loc v.narrow).set! r.loc .uninit }) path two.new v.narrow).own).weaken fun _ s' eq => ?_
      obtain ⟨-, eq⟩ := eq
      exact ⟨_, rfl, by rw [congrArg St.store eq]; exact (one.again two).again (stored_set two.new)⟩
    · exact .pure ⟨_, rfl, one⟩
  split
  · rw [pure_bind]; exact last
  · rename_i emp
    have fw : Flat a := by
      rcases pw with rfl | h
      · exact absurd rfl emp
      · exact h
    refine ((fw.ownDestroy prog n)).and fun _ st eq => ?_
    cases (congrArg St.store eq : st = _)
    exact last

omit [NoCopies prog] in
theorem detPutIn {r : Ref} (path : r.path = []) {w : Value} (cell : S.store[r.loc]? = some w) (pw : Plain w)
    (f : Flat v) (e : Expr) :
    ∃ st, Det T (fun n => putIn prog n env e v r) S () { S with store := st } ∧ Stored S.store st r.loc v.narrow := by
  unfold putIn storeInto
  simp only [bind_assoc]
  have one : Stored S.store (S.store.set! r.loc v.narrow) r.loc v.narrow := stored_set cell
  have last : ∃ st, Det T (fun n => if takesValue e = true then do writeRef r (← moved prog n (evaluators prog n env)
      (← take r)) else Pure.pure () : Nat → EvalM Unit)
      { S with store := S.store.set! r.loc v.narrow } () { S with store := st } ∧ Stored S.store st r.loc v.narrow := by
    split
    · have two : Stored (S.store.set! r.loc v.narrow) ((S.store.set! r.loc v.narrow).set! r.loc .uninit) r.loc .uninit := stored_set one.new
      refine ⟨_, (detTake (S := { S with store := S.store.set! r.loc v.narrow }) path one.new f.narrow).det.bind ?_,
        (one.again two).again (stored_set (v := v.narrow) two.new)⟩
      simp only [f.narrow.moved, pure_bind]
      exact (detWrite (S := { S with store := (S.store.set! r.loc v.narrow).set! r.loc .uninit }) path two.new v.narrow).det
    · exact ⟨_, .pure, one⟩
  obtain ⟨st, d, p⟩ := last
  refine ⟨st, (detInspect path cell).det.bind ((detWrite path cell v.narrow).det.bind ?_), p⟩
  split
  · simp only [pure_bind]; exact d
  · rename_i emp
    have fw : Flat w := by
      rcases pw with rfl | h
      · exact absurd rfl emp
      · exact h
    exact (fw.detDestroy prog).bind d

theorem Scope.cell {s S : Array Value} (sc : Scope s S h env) {b : Binding} (mem : b.ref.loc ∈ cells env) : ∃ w, s[b.ref.loc]? = some w :=
  ⟨_, Array.getElem?_eq_getElem (sc.lt _ mem)⟩

end MojoGrimoire.Soundness.Ended
