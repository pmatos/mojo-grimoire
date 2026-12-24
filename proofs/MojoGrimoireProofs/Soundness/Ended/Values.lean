import MojoGrimoireProofs.Soundness.Ended.Elements

/-!
The values that take no function of the program (`Flat`): copying, moving and
destroying one does nothing, and the cells that hold them are read, written and
emptied whole. The operators on them change nothing of the machine.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

variable {t T : Thunk (List Name)} {s S : St} {v : Value}

theorem Flat.empty (h : Flat v) : v.empty = false := by cases v <;> simp_all [Flat, Value.empty]

theorem Flat.blank (h : Flat v) : v.blank = .uninit := by cases v <;> simp_all [Flat, Value.blank]

theorem Flat.narrow (h : Flat v) : Flat v.narrow := by cases v <;> simp_all [Flat, Value.narrow]

theorem Flat.plain (h : Flat v) : Plain v := .inr h

theorem Plain.blank (h : Plain v) : v.blank = .uninit := by
  rcases h with rfl | h
  · simp [Value.blank]
  · exact h.blank

/-- A value has all the memory it needs where no memory has an address. -/
theorem sureOwn (v : Value) : Sure T (ownMemory v) S v S := by
  intro D
  have state : (get : EvalM Machine).solo (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold ownMemory
  rw [runReadBind, state]
  simp only [St.at, S.quiet.entries]
  rfl

theorem copied_own (prog : Program) [no : NoCopies prog] (n : Nat) (ev : Evaluators) : copied prog n ev = ownMemory := by
  funext v; unfold Interp.copied; rw [no.none]; rfl

theorem sureCopied (v : Value) (prog : Program) [no : NoCopies prog] (n : Nat) (ev : Evaluators) :
    Sure T (copied prog n ev v) S v S := by
  rw [copied_own]
  exact sureOwn v

theorem detCopied (v : Value) (prog : Program) [NoCopies prog] {f : Nat → Nat} {ev : Nat → Evaluators} :
    Det T (fun N => copied prog (f N) (ev N) v) S v S := by
  simp only [copied_own]
  exact (sureOwn v).det

instance {q : Program} [no : NoCopies q] : NoCopies (Elab.stripProgram q) where
  none := by
    have := no.none
    simp only [ownsInits, declaresInit, Elab.stripProgram, List.any_map, List.any_eq_false, Function.comp_apply, ite_true] at this ⊢
    intro sd hsd
    have none := this sd hsd
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, StructDecl.copyInit,
      List.find?_eq_none] at none
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, StructDecl.copyInit,
      List.find?_eq_none, Elab.stripStruct, List.mem_map]
    rintro _ ⟨fd, hfd, rfl⟩
    exact none fd hfd

theorem Flat.moved (h : Flat v) (prog : Program) (n : Nat) (ev : Evaluators) : moved prog n ev v = pure v := by
  unfold Interp.moved; split
  · cases n <;> cases v <;> simp_all [Flat, moveValue]
  · rfl

theorem Flat.movedFrom (h : Flat v) (prog : Program) (n : Nat) (ev : Evaluators) (e : Expr) :
    movedFrom prog n ev e v = pure v := by
  unfold Interp.movedFrom; split
  · rfl
  · split
    · exact h.moved ..
    · rfl

/-- What a declaration gives its variable, which a case may fill with a whole value (`isTakenWhole`). -/
theorem Flat.declared (h : Flat v) (prog : Program) (n : Nat) (ev : Evaluators) (e : Expr) (x : Name) :
    (if isTakenWhole x then pure else Interp.movedFrom prog n ev e) v = pure v := by
  split
  · rfl
  · exact h.movedFrom ..

theorem Flat.shown (h : Flat v) : shownList v = pure v := by cases v <;> simp_all [Flat, shownList]

theorem Flat.written {v : Value} (h : Flat v) (call : GetterCall) : writeValue call v = pure v.show := by
  cases v with
  | list es c =>
    have all : ∀ v ∈ es.toList, writeValue call v = pure v.show := fun v hv => ((Flat.list.mp h).2 v hv).written call
    rw [writeValue, Value.show, List.mapM_subtype (g := writeValue call) fun _ _ => rfl, List.unattach_attach,
      mapM_pure all, pure_bind, List.map_subtype (g := Value.show) fun _ _ => rfl, List.unattach_attach]
  | _ => simp_all [Flat, writeValue]
termination_by sizeOf v
decreasing_by subst_vars; simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem hv; omega

theorem Flat.destroyWith {v : Value} (h : Flat v) (call : GetterCall) : destroyWith call v = pure () := by
  cases v with
  | list es c =>
    have all : ∀ v ∈ es.toList, Interp.destroyWith call v = pure () := fun v hv => ((Flat.list.mp h).2 v hv).destroyWith call
    rw [Interp.destroyWith]
    exact forM_nothing fun ⟨v, hv⟩ _ => all v hv
  | _ => simp_all [Flat, Interp.destroyWith]
termination_by sizeOf v
decreasing_by subst_vars; simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem hv; omega

theorem destroy_other {v : Value} (h : Flat v) (no : ∀ es c, v ≠ .list es c) (prog : Program) (n : Nat) :
    Interp.destroy prog (n + 1) v = nested 3 (pure ()) := by
  cases v with
  | list es c => exact absurd rfl (no es c)
  | _ => simp_all [Flat, Interp.destroy, Value.empty]

/-- A list ends some of its elements in turn: all of them, or only the first when the ends of all do nothing. -/
theorem destroy_list (es : Storage Value) (c : Nat) : ∃ vs : List { v // v ∈ es.toList }, ∀ (prog : Program) (n : Nat),
    Interp.destroy prog (n + 1) (.list es c) = nested 3 ((vs.map (·.1)).forM (Interp.destroy prog n)) := by
  simp only [Interp.destroy, Value.empty, Bool.false_eq_true, ite_false, endElements]
  split
  · rename_i quiet
    simp only [Bool.and_eq_true] at quiet
    exact ⟨[⟨_, first_mem quiet.1.2⟩], fun prog n => by simp⟩
  · exact ⟨es.toList.attach, fun prog n => by rw [List.attach_map_subtype_val, storage_forM]⟩

theorem Flat.ownDestroy {v : Value} (h : Flat v) (prog : Program) (n : Nat) :
    Own t (Interp.destroy prog n v) s fun _ s' => s' = s := by
  cases n with
  | zero => exact Own.fuel
  | succ n =>
    by_cases is : ∃ es c, v = .list es c
    · obtain ⟨es, c, rfl⟩ := is
      obtain ⟨vs, all⟩ := destroy_list es c
      rw [all]
      clear all
      refine Own.nested 3 ?_
      induction vs with
      | nil => exact .pure rfl
      | cons v vs ih =>
        change Own t (Interp.destroy prog n v.1 >>= fun _ => (vs.map (·.1)).forM _) s _
        refine (((Flat.list.mp h).2 v.1 v.2).ownDestroy prog n).and fun _ st eq => ?_
        cases (congrArg St.store eq : st = _)
        exact ih
    · rw [destroy_other h (fun es c e => is ⟨es, c, e⟩) prog n]
      exact Own.nested 3 (P := fun _ s' => s' = s) (.pure rfl)
termination_by sizeOf v
decreasing_by subst_vars; simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem v.2; omega

theorem Flat.detDestroy {v : Value} (h : Flat v) (prog : Program) : Det T (fun n => Interp.destroy prog n v) S () S := by
  refine Det.succ ?_
  by_cases is : ∃ es c, v = .list es c
  · obtain ⟨es, c, rfl⟩ := is
    obtain ⟨vs, all⟩ := destroy_list es c
    simp only [all]
    clear all
    refine Det.nested 3 ?_
    induction vs with
    | nil => exact Det.pure
    | cons v vs ih =>
      change Det T (fun n => Interp.destroy prog n v.1 >>= fun _ => (vs.map (·.1)).forM (Interp.destroy prog n)) S _ _
      exact (((Flat.list.mp h).2 v.1 v.2).detDestroy prog).bind ih
  · simp only [destroy_other h fun es c e => is ⟨es, c, e⟩]
    exact Det.nested 3 Det.pure
termination_by sizeOf v
decreasing_by subst_vars; simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem v.2; omega

/-- Looking at a whole cell. -/
theorem detInspect {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) :
    Sure T (inspectRef r) S v S := by
  refine .ofStep fun D => ?_
  have state : (get : StepM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold inspectRef
  rw [runStepBind, state]
  simp only [St.at, cell, path, Value.get_nil]
  rfl

/-- No location is memory with a number of places. -/
theorem detInMemory (r : Ref) : Sure T (inMemory r) S false S := by
  refine .ofStep fun D => ?_
  have state : (get : StepM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold inMemory
  rw [runStepBind, state]
  simp only [St.at]
  split
  · rename_i e; exact absurd e (S.quiet.arrays _ _ _)
  · rfl

/-- No location has an address. -/
theorem detGone (r : Ref) : Sure T (goneAt r) S () S := by
  refine .ofStep fun D => ?_
  have state : (get : StepM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  have none : ((S.at T D).book.places[r.loc]?.bind ((S.at T D).book.entries[·]?) <|>
      (S.at T D).book.entries.find? fun e => e.buffer && e.home.loc == r.loc) = none := by
    simp only [St.at, S.quiet.entries]
    cases S.book.places[r.loc]? <;> rfl
  unfold goneAt
  rw [runStepBind, state]
  simp only [none]
  rw [runStepBind, (detInMemory r).step D]
  rfl

/-- A whole cell is no memory without a value: that is memory with a number of places. -/
theorem sureSomething {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (prog : Program) :
    Sure T (nothingAt prog r) S false S := by
  unfold nothingAt
  refine (detInspect path cell).bind ((detInMemory r).bind ?_)
  simp only [Bool.and_false, Bool.false_eq_true, ite_false]
  exact .pure

/-- Reading a place whose value is there. -/
theorem sureRead {r : Ref} (look : Sure T (inspectRef r) S v S) (whole : v.initialized = true) (el : Bool) :
    Sure T (readRef r el) S v S := by
  unfold readRef
  rw [lift_bind]
  refine look.bind ?_
  have read : (readValue v : StepM Value) = Pure.pure v := by simp [readValue, whole]
  rw [read]
  cases v <;> first | (simp [Value.initialized] at whole; done) | (simp only [whole, ite_true, Bool.false_and, Bool.false_eq_true, ite_false]; split <;> exact .pure)

theorem detRead {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (h : Flat v) (el : Bool) :
    Sure T (readRef r el) S v S := sureRead (detInspect path cell) h.initialized el

/-- Writing to a place. -/
theorem sureWrite {r : Ref} {u v' : Value} (cell : S.store[r.loc]? = some v) (set : v.set r.path u = some v') :
    Sure T (writeRef r u) S () { S with store := S.store.set! r.loc v' } := by
  refine .ofStep fun D => ?_
  have state : (get : StepM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  have may : (S.at T D).book.readOnly.contains r.loc = false := by
    change S.book.readOnly.contains r.loc = false
    rw [S.quiet.readOnly]; rfl
  unfold writeRef
  rw [runStepBind, state]
  simp only [may, Bool.false_eq_true, ite_false]
  rw [runStepBind, state]
  simp only [St.at, cell, set]
  rfl

theorem detWrite {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (w : Value) :
    Sure T (writeRef r w) S () { S with store := S.store.set! r.loc w } := sureWrite cell (by rw [path]; rfl)

theorem detAlloc (w : Value) :
    Sure T (alloc w) S ⟨S.store.size, []⟩ { S with store := S.store.push w } := fun _ => rfl

/-- The type of a location that is no memory with a number of places. -/
def NoArray (u : Ty) : Prop := ∀ e n, u ≠ .array e n

theorem Unaddressed.insert {book : AddressBook} (h : Unaddressed book) {u : Ty} (no : NoArray u) (l : Nat) :
    Unaddressed { book with arrays := book.arrays.insert l u } where
  entries := h.entries
  readOnly := h.readOnly
  arrays k e n := by
    rw [Std.HashMap.getElem?_insert]
    split
    · intro eq; exact no e n (Option.some.inj eq)
    · exact h.arrays k e n

/-- The book after `noteArray`. -/
def notedBook (book : AddressBook) (l : Nat) (u : Ty) : AddressBook :=
  if u matches .array .. | .list _ then { book with arrays := book.arrays.insert l u } else book

theorem Unaddressed.noted {book : AddressBook} (h : Unaddressed book) {u : Ty} (no : NoArray u) (l : Nat) :
    Unaddressed (notedBook book l u) := by
  unfold notedBook
  generalize (match u with | .array .. | .list _ => true | _ => false) = b
  cases b
  · exact h
  · exact h.insert no l

/-- What `noteArray` leaves. -/
def St.noted (S : St) (l : Nat) (u : Ty) (no : NoArray u) : St := { S with book := notedBook S.book l u, quiet := S.quiet.noted no l }

theorem detNote (l : Nat) (u : Ty) (no : NoArray u) : Sure T (noteArray l u) S () (S.noted l u no) := by
  intro D
  simp only [noteArray, St.noted, St.at, notedBook]
  cases u <;> rfl

theorem detAllocAs (u : Ty) (no : NoArray u) (w : Value) :
    Sure T (allocAs u w) S ⟨S.store.size, []⟩ (St.noted { S with store := S.store.push w } S.store.size u no) := by
  unfold allocAs
  simp only [lift_bind, lift_pure]
  exact (detAlloc w).bind ((detNote _ u no).bind .pure)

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

/-- The end of a value that is no struct is never left out. -/
theorem sureKeeps {v : Value} (no : isStruct v = false) (r : Ref) : Sure T (keepsBytes r v) S false S := by
  refine .ofStep fun D => ?_
  cases v <;> first | rfl | cases no

theorem Flat.notStruct (h : Flat v) : isStruct v = false := by cases v <;> first | rfl | (simp [Flat] at h; done)

theorem whole_direct {r : Ref} (path : r.path = []) : r.throughBytes = false := by simp [Ref.throughBytes, path]

/-- Ending a whole cell that holds a value, or, if asked, one that may hold none. -/
theorem ownDestroyRef {r : Ref} (path : r.path = []) (cell : s.store[r.loc]? = some v) (prog : Program) (n : Nat)
    (ifPresent : Bool) (h : Flat v ∨ Plain v ∧ ifPresent = true) :
    Own t (destroyRef r (destroy prog n) ifPresent) s fun _ s' => Cleared s.store s'.store r.loc := by
  unfold destroyRef
  rw [whole_direct path, Bool.or_false]
  refine (detInspect path cell).own.and fun a st eq => ?_
  obtain ⟨rfl, eq⟩ := eq
  have eq : st = s.store := congrArg St.store eq
  subst eq
  by_cases e : (ifPresent && a.empty) = true
  · rw [ite_eq_left e]
    have none : a = .uninit := by
      rcases h with h | ⟨rfl | h, _⟩
      · simp [h.empty] at e
      · rfl
      · simp [h.empty] at e
    subst none
    exact .pure ⟨rfl, fun _ _ => cell, fun _ _ => rfl⟩
  · rw [ite_eq_right e]
    have flat : Flat a := by
      rcases h with h | ⟨h, rfl⟩
      · exact h
      · rcases h with rfl | h
        · simp [Value.empty] at e
        · exact h
    refine (sureKeeps flat.notStruct r).own.and fun a st eq => ?_
    obtain ⟨rfl, eq⟩ := eq
    have eq : st = s.store := congrArg St.store eq
    subst eq
    simp only [Bool.false_eq_true, ite_false]
    rw [flat.blank]
    refine (detWrite path cell .uninit).own.and fun a st eq => ?_
    obtain ⟨-, eq⟩ := eq
    have eq : st = s.store.set! r.loc .uninit := congrArg St.store eq
    subst eq
    refine (flat.ownDestroy prog n).weaken fun _ s' h => ?_
    subst h
    exact cleared_set

theorem detDestroyRef {r : Ref} (path : r.path = []) (cell : S.store[r.loc]? = some v) (prog : Program)
    (ifPresent : Bool) (h : Flat v ∨ Plain v ∧ ifPresent = true) :
    ∃ st, Det T (fun n => destroyRef r (destroy prog n) ifPresent) S () { S with store := st } ∧
      Cleared S.store st r.loc := by
  unfold destroyRef
  rw [whole_direct path, Bool.or_false]
  by_cases e : (ifPresent && v.empty) = true
  · have none : v = .uninit := by
      rcases h with h | ⟨rfl | h, _⟩
      · simp [h.empty] at e
      · rfl
      · simp [h.empty] at e
    subst none
    exact ⟨S.store, (detInspect path cell).det.bind (by simp only [ite_eq_left e]; exact Det.pure),
      rfl, fun _ _ => cell, fun _ _ => rfl⟩
  · have flat : Flat v := by
      rcases h with h | ⟨h, rfl⟩
      · exact h
      · rcases h with rfl | h
        · simp [Value.empty] at e
        · exact h
    refine ⟨S.store.set! r.loc .uninit, (detInspect path cell).det.bind ?_, cleared_set⟩
    simp only [ite_eq_right e, flat.blank]
    refine (sureKeeps flat.notStruct r).det.bind ?_
    simp only [Bool.false_eq_true, ite_false]
    exact (detWrite path cell .uninit).det.bind (flat.detDestroy prog)

/-! # Operators -/

theorem still_asTruth (v : Value) : Still (asTruth v) fun b => truthOf v = some b := by
  unfold asTruth; split
  · exact .pure (by assumption)
  · exact .stuck _

theorem still_asBool (v : Value) : Still (asBool v) fun b => v = .bool b := by
  unfold asBool; split
  · exact .pure rfl
  · exact .stuck _

theorem flat_int {n : Int} : Flat (.int n) := by simp [Flat]
theorem flat_intLit {n : Int} : Flat (.intLit n) := by simp [Flat]
theorem flat_bool {b : Bool} : Flat (.bool b) := by simp [Flat]
theorem flat_none : Flat .none := by simp [Flat]

theorem still_unary {op : UnOp} (hop : ∀ t, op ≠ .cast t) (h : Flat v) : Still (unary op v) Flat := by
  unfold unary
  split <;> first
    | exact .pure flat_int
    | exact .pure flat_intLit
    | exact .pure flat_bool
    | exact .pure h
    | exact .stuck _
    | exact (still_asTruth _).bind fun _ _ => .pure flat_bool
    | exact (hop _ rfl).elim
    | (simp [Flat] at h; done)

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
      | exact .pure flat_int | exact .pure flat_intLit | exact .pure flat_bool
      | exact (still_scalarBinary ..).bind fun _ _ => .pure flat_int
  have literals (x y : Int) : Still (literalBinary op x y) Flat := by
    unfold literalBinary
    split <;> first | exact .pure flat_int | exact .pure flat_intLit | exact .pure flat_bool | exact .fail _ | exact .throw (e := .outside _) trivial
  have bits (x y : Bool) : Still (computed op (.bool x) (.bool y) c) Flat := by
    unfold computed
    refine Still.bind (P := fun _ => True) ?_ fun _ _ => .pure flat_bool
    split <;> first | exact .pure trivial | exact .stuck _
  unfold binary
  split
  · cases a <;> cases b <;> first
      | (simp [Flat] at ha; done)
      | (simp [Flat] at hb; done)
      | exact ints ..
      | exact literals ..
      | exact bits ..
      | exact .stuck _
  · cases a <;> cases b <;> first
      | (simp [Flat] at ha; done)
      | (simp [Flat] at hb; done)
      | (simp only []; split <;> first | exact .pure flat_int | exact .pure flat_intLit | exact .pure flat_bool | exact .stuck _)

theorem run_bind_ok {α β : Type} {x : EvalM α} {f : α → EvalM β} {b : β} {m m' : Machine}
    (h : (x >>= f).solo m = (.ok b, m')) : ∃ a m'', x.solo m = (.ok a, m'') ∧ (f a).solo m'' = (.ok b, m') := by
  rw [runReadBind] at h
  split at h
  · exact ⟨_, _, by assumption, h⟩
  · cases h

end MojoGrimoire.Soundness.Ended
