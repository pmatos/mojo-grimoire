import MojoGrimoireProofs.Soundness.Ended.Cells

/-!
The values of the scalar fragment have no parts (`Flat`): copying, moving and
destroying one does nothing, and the cells that hold them are read, written and
emptied whole. The operators on them change nothing of the machine.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S : St} {v : Value}

theorem Flat.initialized (h : Flat v) : v.initialized = true := by cases v <;> simp_all [Flat, Value.initialized]

theorem Flat.empty (h : Flat v) : v.empty = false := by cases v <;> simp_all [Flat, Value.empty]

theorem Flat.blank (h : Flat v) : v.blank = .uninit := by cases v <;> simp_all [Flat, Value.blank]

theorem Flat.narrow (h : Flat v) : Flat v.narrow := by cases v <;> simp_all [Flat, Value.narrow]

theorem Flat.plain (h : Flat v) : Plain v := .inr h

theorem Plain.blank (h : Plain v) : v.blank = .uninit := by
  rcases h with rfl | h
  · simp [Value.blank]
  · exact h.blank

theorem Flat.copied (h : Flat v) (prog : Program) (n : Nat) (ev : Evaluators) : copied prog n ev v = pure v := by
  unfold Interp.copied; split
  · cases n <;> cases v <;> simp_all [Flat, copyValue]
  · rfl

theorem Flat.moved (h : Flat v) (prog : Program) (n : Nat) (ev : Evaluators) : moved prog n ev v = pure v := by
  unfold Interp.moved; split
  · cases n <;> cases v <;> simp_all [Flat, moveValue]
  · rfl

theorem Flat.movedFrom (h : Flat v) (prog : Program) (n : Nat) (ev : Evaluators) (e : Expr) :
    movedFrom prog n ev e v = pure v := by
  unfold Interp.movedFrom; split
  · exact h.moved ..
  · rfl

theorem Flat.shown (h : Flat v) : shownList v = pure v := by cases v <;> simp_all [Flat, shownList]

theorem Flat.written (h : Flat v) (call : GetterCall) : writeValue call v = pure v.show := by
  cases v <;> simp_all [Flat, writeValue]

theorem Flat.destroyWith (h : Flat v) (call : GetterCall) : destroyWith call v = pure () := by
  cases v <;> simp_all [Flat, Interp.destroyWith]

theorem Flat.destroy (h : Flat v) (prog : Program) (n : Nat) : destroy prog (n + 1) v = nested 3 (pure ()) := by
  cases v <;> simp_all [Flat, Interp.destroy, Value.empty]

theorem Flat.notRef (h : Flat v) : Flat v := h

theorem Det.own {α : Type} {x : EvalM α} {a : α} {st : Array Value}
    (h : Det t 0 x s a { s with store := st }) : Own t 0 x s fun b s' => b = a ∧ s' = { s with store := st } :=
  fun d => .inr ⟨a, st, h d (by omega), by omega, rfl, rfl⟩

theorem Flat.ownDestroy (h : Flat v) (prog : Program) (n : Nat) :
    Own t 0 (Interp.destroy prog n v) s fun _ s' => s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n => rw [h.destroy]; exact (Own.nested 3 (P := fun _ s' => s' = s) (.pure rfl)).weaken (Nat.zero_le _) fun _ _ h => h

theorem Flat.detDestroy (h : Flat v) (prog : Program) {n : Nat} (hn : 1 ≤ n) :
    Det T 3 (Interp.destroy prog n v) S () S := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [h.destroy]; exact Det.nested 3 (Det.pure (k := 0))

/-- Looking at a whole cell. -/
theorem detInspect {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) :
    Det T 0 (inspectRef r) S v S := by
  intro D _
  have state : (get : EvalM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold inspectRef
  rw [runReadBind, state]
  simp only [St.at, cell, path, Value.get]
  rfl

theorem detRead {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (h : Flat v) (el : Bool) :
    Det T 0 (readRef r el) S v S := by
  unfold readRef
  refine (detInspect path cell).bind ?_
  cases v <;> first
    | exact h.elim
    | (cases el <;> simp only [readValue, Value.initialized] <;> exact Det.pure)

theorem detWrite {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (w : Value) :
    Det T 0 (writeRef r w) S () { S with store := S.store.set! r.loc w } := by
  intro D _
  have state : (get : EvalM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold writeRef
  rw [runReadBind, state]
  simp only [St.at, cell, path, Value.set]
  rfl

theorem detAlloc (w : Value) :
    Det T 0 (alloc w) S ⟨S.store.size, []⟩ { S with store := S.store.push w } := fun _ _ => rfl

theorem get_set (a : Array Value) (l k : Nat) (w : Value) :
    (a.set! l w)[k]? = if k = l ∧ l < a.size then some w else a[k]? := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : l = k
  · subst h
    by_cases h : l < a.size <;> simp [h]
  · have : ¬ k = l := fun e => h e.symm
    simp [h, this]

/-- The store once the cell `l` holds nothing. -/
structure Cleared (s s' : Array Value) (l : Nat) : Prop where
  size : s'.size = s.size
  gone : ∀ v, s[l]? = some v → s'[l]? = some .uninit
  rest : ∀ k, k ≠ l → s'[k]? = s[k]?

theorem cleared_set {s : Array Value} {l : Nat} : Cleared s (s.set! l .uninit) l where
  size := by simp
  gone v h := by
    obtain ⟨lt, -⟩ := Array.getElem?_eq_some_iff.mp h
    rw [get_set]; simp [lt]
  rest k h := by rw [get_set]; simp [h]

/-- Ending a whole cell that holds a value, or, if asked, one that may hold none. -/
theorem ownDestroyRef {r : Ref} (path : r.path = []) (cell : s.store[r.loc]? = some v) (prog : Program) (n : Nat)
    (ifPresent : Bool) (h : Flat v ∨ Plain v ∧ ifPresent = true) :
    Own t 0 (destroyRef r (destroy prog n) ifPresent) s fun _ s' => Cleared s.store s'.store r.loc := by
  unfold destroyRef
  refine ((detInspect path cell).own.bind (k' := 0) fun a st eq => ?_).weaken (Nat.zero_le _) fun _ _ h => h
  obtain ⟨rfl, eq⟩ := eq
  have eq : st = s.store := congrArg St.store eq
  subst eq
  by_cases e : (ifPresent && a.empty) = true
  · rw [ite_eq_left e]
    refine .pure ⟨rfl, ?_, fun _ _ => rfl⟩
    intro v hv
    have : a = v := by rw [cell] at hv; cases hv; rfl
    subst this
    rcases h with h | ⟨h, _⟩
    · simp [h.empty] at e
    · rcases h with rfl | h
      · exact cell
      · simp [h.empty] at e
  · rw [ite_eq_right e]
    have flat : Flat a := by
      rcases h with h | ⟨h, rfl⟩
      · exact h
      · rcases h with rfl | h
        · simp [Value.empty] at e
        · exact h
    rw [flat.blank]
    refine ((detWrite path cell .uninit).own.bind (k' := 0) fun a st eq => ?_).weaken (Nat.zero_le _) fun _ _ h => h
    obtain ⟨-, eq⟩ := eq
    have eq : st = s.store.set! r.loc .uninit := congrArg St.store eq
    subst eq
    refine (flat.ownDestroy prog n).weaken (Nat.le_refl _) fun _ s' h => ?_
    subst h
    exact cleared_set

theorem detDestroyRef {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (prog : Program) {n : Nat}
    (hn : 1 ≤ n) (ifPresent : Bool) (h : Flat v ∨ Plain v ∧ ifPresent = true) :
    ∃ st, Det T 3 (destroyRef r (destroy prog n) ifPresent) S () { S with store := st } ∧
      Cleared S.store st r.loc := by
  unfold destroyRef
  by_cases e : (ifPresent && v.empty) = true
  · refine ⟨S.store, ((detInspect path cell).more (by omega)).bind (by simp only [ite_eq_left e]; exact Det.pure), rfl, ?_, fun _ _ => rfl⟩
    intro v' hv
    have : v = v' := by rw [cell] at hv; cases hv; rfl
    subst this
    rcases h with h | ⟨h, _⟩
    · simp [h.empty] at e
    · rcases h with rfl | h
      · exact cell
      · simp [h.empty] at e
  · have flat : Flat v := by
      rcases h with h | ⟨h, rfl⟩
      · exact h
      · rcases h with rfl | h
        · simp [Value.empty] at e
        · exact h
    refine ⟨S.store.set! r.loc .uninit, ((detInspect path cell).more (by omega)).bind ?_, cleared_set⟩
    rw [ite_eq_right e, flat.blank]
    exact ((detWrite path cell .uninit).more (by omega)).bind (flat.detDestroy prog hn)

/-! # Operators -/

theorem still_asTruth (v : Value) : Still (asTruth v) fun b => truthOf v = some b := by
  unfold asTruth; split
  · exact .pure (by assumption)
  · exact .stuck _

theorem still_asBool (v : Value) : Still (asBool v) fun b => v = .bool b := by
  unfold asBool; split
  · exact .pure rfl
  · exact .stuck _

theorem still_unary {op : UnOp} (hop : ∀ t, op ≠ .cast t) (h : Flat v) : Still (unary op v) Flat := by
  unfold unary
  split <;> first
    | exact .pure trivial
    | exact .pure h
    | exact .stuck _
    | exact (still_asTruth _).bind fun _ _ => .pure trivial
    | exact h.elim
    | exact (hop _ rfl).elim

theorem still_scalarBinary (op : BinOp) (x y : ScalarInt) (c : Unit → Bool) :
    Still (scalarBinary op x y c) fun _ => True := by
  have rest : Still (do
      let some o := op.intOp? |
        if op == .div then return .ofInt x.kind (x.toInt.tdiv y.toInt)
        stuck "an operator that numbers lack"
      match o.eval x y with
      | .ok r => pure r
      | .error .negativeExponent => fail .negativePower
      | .error .shiftOutsideWidth => throw (.outside "a shift by a count outside the width of its type")
      | .error .mixedKinds => stuck "operands of two number types" : EvalM ScalarInt) fun _ => True := by
    split
    · split <;> first | exact .pure trivial | exact .fail _ | exact .stuck _ | exact .throw (e := .outside _) trivial
    · split
      · exact .pure trivial
      · exact .stuck _
  unfold scalarBinary
  simp only [] at rest ⊢
  split
  · split
    · exact rest
    · exact (Still.throw (e := .outside _) (P := fun _ => True) trivial).bind fun _ _ => rest
  · exact rest

theorem still_binary (op : BinOp) {a b : Value} (ha : Flat a) (hb : Flat b) (c : Unit → Bool) :
    Still (binary op a b c) Flat := by
  have ints (x y : Int) : Still (intBinary op x y c) Flat := by
    unfold intBinary
    split <;> first
      | exact .pure trivial
      | exact (still_scalarBinary ..).bind fun _ _ => .pure trivial
  have literals (x y : Int) : Still (literalBinary op x y) Flat := by
    unfold literalBinary
    split <;> first | exact .pure trivial | exact .fail _ | exact .throw (e := .outside _) trivial
  have bits (x y : Bool) : Still (computed op (.bool x) (.bool y) c) Flat := by
    unfold computed
    refine Still.bind (P := fun _ => True) ?_ fun _ _ => .pure trivial
    split <;> first | exact .pure trivial | exact .stuck _
  unfold binary
  split
  · cases a <;> cases b <;> first
      | exact ha.elim
      | exact hb.elim
      | exact ints ..
      | exact literals ..
      | exact bits ..
      | exact .stuck _
  · cases a <;> cases b <;> first
      | exact ha.elim
      | exact hb.elim
      | (simp only []; split <;> first | exact .pure trivial | exact .stuck _)

theorem run_bind_ok {α β : Type} {x : EvalM α} {f : α → EvalM β} {b : β} {m m' : Machine}
    (h : (x >>= f).run m = (.ok b, m')) : ∃ a m'', x.run m = (.ok a, m'') ∧ (f a).run m'' = (.ok b, m') := by
  rw [runReadBind] at h
  split at h
  · exact ⟨_, _, by assumption, h⟩
  · cases h

end MojoGrimoire.Soundness.Ended
