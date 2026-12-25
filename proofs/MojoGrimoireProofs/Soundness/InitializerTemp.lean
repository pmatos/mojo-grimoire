import MojoGrimoireProofs.Soundness.InitializerEntry
import MojoGrimoireProofs.Soundness.InitializerRun
import MojoGrimoireProofs.Soundness.StructConstruct

/-!
The steps by which `return` in an initializer replaces the receiver: the
value held in a temporary, the receiver destroyed and assigned, and the
temporary taken and cleaned up. `Soundness/InitializerReplace.lean` puts
them together.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {name : Name} {rest env : Env} {loc fuel : Nat}
  {val : Value} {m : Machine} {refs : Bool} {e : Expr} {old : Array Value}

/-- What the end of the receiver `v` leaves in its cell: its blank, or `v`
itself when it is empty or a struct whose end runs nothing. -/
def EndedReceiver (v w : Value) : Prop := w = v ∨ w = v.blank

/-- What is left of a receiver has its shape. -/
theorem EndedReceiver.typed {v w : Value} {t : Ty} (ended : EndedReceiver v w) (typed : InitializerValue prog t v) :
    InitializerValue prog t w := by
  rcases ended with rfl | rfl
  · exact typed
  · exact typed.blank

/-- What is left of a receiver is empty or whole, as the receiver was. -/
theorem EndedReceiver.prior {v w : Value} {t : Ty} (ended : EndedReceiver v w)
    (prior : v.empty = true ∨ WholeValue prog t v) : w.empty = true ∨ WholeValue prog t w := by
  rcases ended with rfl | rfl
  · exact prior
  · exact .inl (blank_empty _)

/-- A variable that is wholly present or wholly absent ends at once. -/
theorem dropPresentWhole {α : Type} {destroy : Value → EvalM Unit} {next : Unit → EvalM α}
    {post : α → Array Value → Prop} {ret : Result → Array Value → Prop}
    (slot : m.store[loc]? = some val) (filled : (val.empty || val.initialized) = true)
    (run : Executes (destroyRef ⟨loc, []⟩ destroy true >>= next) m post ret) :
    Executes (dropPresent ⟨loc, []⟩ destroy >>= next) m post ret := by
  simp only [dropPresent, bind_assoc]
  apply (inspectRoot slot).bindExec
  cases val <;> first | exact run | (simp only [filled, ite_true]; exact run)

/-- End the old receiver, keeping the rest of the store unchanged. -/
theorem dropInitializerReceiver
    (lookup : env.lookup "self" = some ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩)
    (slot : m.store[loc]? = some val) (noDeinit : NoDeinit prog)
    (prior : val.empty = true ∨ WholeValue prog (.struct name) val) :
    Executes (execStmt prog fuel refs env (.dropIfPresent (.var "self"))) m
      (fun result store => result = env ∧ ∃ w, EndedReceiver val w ∧ store = m.store.setIfInBounds loc w) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt]
    apply Executes.nested 1
    apply (readVariableRef lookup prog n m).bindExec
    have filled : (val.empty || val.initialized) = true := by
      rcases prior with empty | whole
      · simp [empty]
      · simp [whole.initialized]
    apply dropPresentWhole slot filled
    simp only [destroyRef, bind_assoc]
    apply (inspectRoot slot).bindExec
    have kept : ∃ w, EndedReceiver val w ∧ m.store = m.store.setIfInBounds loc w := by
      obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp slot
      exact ⟨val, .inl rfl, by simp [Array.setIfInBounds, lt, ← eq]⟩
    rcases prior with empty | whole
    · simp only [empty]
      exact Executes.pure ⟨rfl, kept⟩
    · refine Executes.bind (q := fun _ store => ∃ w, EndedReceiver val w ∧ store = m.store.setIfInBounds loc w) ?_
        fun _ _ held => Executes.pure ⟨rfl, held⟩
      simp only [whole.notEmpty, Bool.and_false, Bool.false_eq_true, ite_false]
      refine Executes.unlessKept (fun _ => kept) ?_
      apply (writeRoot slot val.blank).bind
      intro _ state stored
      exact (destroyWhole noDeinit whole n state).executes.weaken fun _ _ h => h.2 ▸ ⟨_, .inr rfl, stored⟩

/-- The replacement can be computed directly or moved from a temporary.
In either case its destination is empty or whole. The extra postcondition records
what remains of the temporary, if any. -/
theorem assignInitializerReceiver {keep : Array Value → Prop} (structs : PlainStructs prog)
    (noDeinit : NoDeinit prog) (made : (Stmt.assign (.var "self") e).unmade? = none) (other : assignsSelf (.var "self") e = false)
    (lookup : env.lookup "self" = some ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩)
    (value : ∀ n < fuel, Executes (evalExpr prog n env e true) m (fun w store =>
      WholeValue prog (.struct name) w ∧ ∃ blank, store[loc]? = some blank ∧
          (blank.empty = true ∨ WholeValue prog (.struct name) blank) ∧
        Overwrites rest (old.setIfInBounds loc blank) store ∧ keep (store.setIfInBounds loc w.narrow))) :
    Executes (execStmt prog fuel refs env (.assign (.var "self") e)) m
      (fun result store => result = env ∧ InitializerPost prog name [] rest loc old
        (receiverEnv name loc rest) store ∧ keep store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    obtain ⟨k, same⟩ := evaluators_destroy prog n env
    rw [execStmt, made]
    simp only [other, storeMoved_plain structs, same, Bool.false_eq_true, ite_false]
    apply Executes.nested 1
    have target : env.lookup "self" =
        some (varBinding loc (paramState ⟨.out, "self", .struct name⟩) (some .out)) := lookup
    refine Executes.bind (q := fun _ store => InitializerPost prog name [] rest loc old
        (receiverEnv name loc rest) store ∧ keep store)
      (assignVariable target n (value n (Nat.lt_succ_self _)) ?_) fun _ _ held => Executes.pure ⟨rfl, held⟩
    rintro w state ⟨whole, blank, slot, empty, grown, kept⟩
    have ready : ReceiverPathReady prog (.struct name) [] w.narrow :=
      ⟨whole.narrow.initializerValue, fun _ missing =>
        absurd missing (initializedPath_not_blank _ _ whole.narrow.initialized)⟩
    have done := grown.setReceiver loc w.narrow
    rw [Array.setIfInBounds_setIfInBounds] at done
    unfold storeInto
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w.narrow).bind
    intro _ next written
    have stored : InitializerPost prog name [] rest loc old (receiverEnv name loc rest) next.store ∧ keep next.store :=
      ⟨⟨rfl, w.narrow, ready, by rw [written]; exact done⟩, by rw [written]; exact kept⟩
    refine Executes.unlessKeptOver (fun _ => stored) ?_
    rcases empty with empty | old
    · simp only [empty]
      exact Executes.pure stored
    · simp only [old.notEmpty]
      exact (destroyWhole noDeinit old k next).executes.weaken fun _ _ h => h.2 ▸ stored

/-- Moving from the fresh cell leaves it empty, including for a struct
with no fields. -/
theorem takeInitializerTemp {i : Nat}
    (temp : env.lookup "%init" = some ⟨⟨i, []⟩, true, .unknown, false, none⟩)
    (slot : m.store[i]? = some val) (whole : WholeValue prog (.struct name) val) :
    Executes (evalExpr prog fuel env (.transfer (.var "%init")) true) m
      (fun w store => w = val ∧ store = m.store.setIfInBounds i val.blank) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    apply Executes.nested 1
    apply (readVariableRef temp prog n m).bindExec
    simp only [take, lift_bind, lift_pure]
    apply (readReceiver slot whole).bindExec
    apply (writeRoot slot val.blank).bind
    exact fun _ _ stored => Executes.pure ⟨rfl, stored⟩

/-- The cell `i` of a moved temporary holds no value. -/
def TempCleared (i : Nat) (store : Array Value) : Prop := ∃ w, store[i]? = some w ∧ w.empty = true

/-- Cleanup visits the temporary after the ordinary parameters. As
none of them names its cell, it still holds the blank left by the move. -/
theorem cleanupInitializerTemp {i k : Nat} (allocated : ∀ b ∈ rest, b.2.ref.loc < i) {b : Name × Binding}
    (mem : b ∈ ("%init", ⟨⟨i, []⟩, true, .unknown, false, none⟩) :: receiverEnv name loc rest)
    (owned : b.2.owned = true)
    (held : InitializerExit prog name rest loc old m.store ∧ TempCleared i m.store) :
    Executes (destroyRef b.2.ref (destroy prog k) (ifPresent := true)) m
      (fun _ store => InitializerExit prog name rest loc old store ∧ TempCleared i store) := by
  obtain ⟨exit, blank, slot, moved⟩ := held
  rcases List.mem_cons.mp mem with rfl | mem
  · simp only [destroyRef]
    apply (inspectRoot slot).bindExec
    simp only [moved]
    exact Executes.pure ⟨exit, blank, slot, moved⟩
  have mem := owned_receiverEnv mem owned
  obtain ⟨w, ready, confined, bindings, owners⟩ := exit
  have inside : b ∈ named rest := by
    by_cases inside : b ∈ named rest
    · exact inside
    · rw [owned_of_unnamed mem inside] at owned; cases owned
  have step := cleanupRoot (fuel := k) bindings owners inside
  simp only [owned, ite_true] at step
  exact step.weaken fun _ _ ⟨clean, more⟩ => ⟨⟨w, ready, confined.trans more, clean, owners⟩, blank,
    (more.outside i (getElem?_eq_some_iff.mp slot).choose fun b mem =>
      Nat.ne_of_lt (allocated b (mem_of_named mem))).trans slot, moved⟩

/-- A statement that never leaves the body needs no cleanup. -/
theorem Executes.unwindQuiet {release : Env → EvalM Unit} {destroy : Value → EvalM Unit}
    {drop : List Place → EvalM Unit} {s : Stmt} {later : List Stmt} {step : EvalM Env}
    {post : Env → Array Value → Prop} {ret : Result → Array Value → Prop} (run : Executes step m post) :
    Executes (Interp.unwindStep env release destroy drop s later step) m post ret :=
  (run.unwindStep (fun _ _ _ _ h => h.elim) (fun _ _ (h : False) => h.elim) (ret' := fun _ _ => False)).mono
    (fun _ _ h => h) (fun _ _ h => h.elim)

/-- After the replacement, the bare return prevents any suffix from running.
Each variable that it destroys keeps the state of the exit. -/
theorem returnAfterReplacement {tail : List Stmt} {kept : Array Value → Prop} (here : kept m.store)
    (each : ∀ b ∈ env, b.2.owned = true → ∀ k (t : Machine), kept t.store →
      Executes (destroyRef b.2.ref (destroy prog k) (ifPresent := true)) t fun _ => kept) :
    Executes (execBlock prog fuel refs env (.ret none :: tail)) m (fun _ _ => False) (fun _ => kept) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execBlock]
    refine Executes.bind (q := fun _ _ => False) ?_ (fun _ _ h => h.elim)
    have release {entries : Env} (included : ∀ b ∈ entries, b ∈ env) (t : Machine) (held : kept t.store) :
        Executes (destroyOwned prog n entries) t fun _ => kept :=
      destroyOwnedKeeps n entries (fun b mem => each b (included b mem)) held
    refine Executes.unwindStep (ret := fun _ => kept) ?_
      (fun _ _ mem t held => release (List.forall_mem_singleton.mpr (unwindOrder_mem (.inr mem))) t held)
      (fun _ t held => release (fun _ mem => unwindOrder_mem (.inl mem)) t held)
    cases n with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [execStmt, show (Stmt.ret none).unmade? = none from rfl]
      apply Executes.nested 1
      simp only [returnStmt, pure_bind]
      exact Executes.returned here

end MojoGrimoire.Soundness
