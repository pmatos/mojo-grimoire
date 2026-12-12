import MojoGrimoire.Soundness.InitializerRun

/-!
A value return in an initializer runs a replacement followed by a bare
return. The expression can allocate and mutate scalar parameters. When
it reads the receiver, its temporary is allocated after those effects
and moved out before cleanup. Otherwise evaluation starts with the
receiver already cleared.

The block rule in `InitializerReturn` supplies the old receiver’s
lifetime guarantee from validation, separately from the expression
guarantee at smaller fuel.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {name : Name} {rest env : Env} {loc fuel : Nat}
  {val : Value} {m : Machine} {refs : Bool} {e : Expr} {old : Array Value}

/-- A conditional drop leaves an empty receiver alone. -/
def clearedReceiver (v : Value) : Value := if v.empty then v else v.blank

/-- End the old receiver, keeping the rest of the store unchanged. -/
theorem dropInitializerReceiver
    (lookup : env.lookup "self" = some ⟨⟨loc, []⟩, false, .struct name, false⟩)
    (slot : m.store[loc]? = some val) (noDeinit : NoDeinit prog)
    (prior : val.empty = true ∨ WholeValue prog (.struct name) val) :
    Executes (execStmt prog fuel refs env (.dropIfPresent (.var "self"))) m
      (fun result store => result = env ∧ store = m.store.setIfInBounds loc (clearedReceiver val)) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt]
    apply Executes.nested 1
    apply (readVariableRef lookup prog n m).bindExec
    simp only [destroyRef, bind_assoc]
    apply (inspectRoot slot).bindExec
    rcases prior with empty | whole
    · obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp slot
      simp only [empty, Bool.and_self, ite_true, pure_bind]
      exact Executes.pure ⟨rfl, by simp only [clearedReceiver, empty, ite_true]; simp [Array.setIfInBounds, lt, ← eq]⟩
    · simp only [bind_assoc, whole.notEmpty, Bool.and_false, Bool.false_eq_true, ite_false, clearedReceiver]
      apply (writeRoot slot val.blank).bind
      intro _ state stored
      exact (destroyWhole noDeinit whole n state).bindExec (Executes.pure ⟨rfl, stored⟩)

/-- The replacement can be computed directly or moved from a temporary.
In either case its destination is empty. The extra postcondition records
what remains of the temporary, if any. -/
theorem assignInitializerReceiver {keep : Array Value → Prop}
    (lookup : env.lookup "self" = some ⟨⟨loc, []⟩, false, .struct name, false⟩)
    (value : ∀ n < fuel, Executes (evalExpr prog n env e) m (fun w store =>
      WholeValue prog (.struct name) w ∧ ∃ blank, store[loc]? = some blank ∧ blank.empty = true ∧
        Overwrites rest (old.setIfInBounds loc blank) store ∧ keep (store.setIfInBounds loc w.narrow))) :
    Executes (execStmt prog fuel refs env (.assign (.var "self") e)) m
      (fun result store => result = env ∧ InitializerPost prog name [] rest loc old
        (receiverEnv name loc rest) store ∧ keep store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    apply Executes.nested 1
    have target : env.lookup "self" =
        some (varBinding loc (paramState ⟨.out, "self", .struct name⟩)) := lookup
    apply (assignVariable target n (value n (Nat.lt_succ_self _))).bind
    rintro ⟨w, r⟩ state ⟨⟨whole, blank, slot, empty, grown, kept⟩, rfl⟩
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w.narrow).bind
    intro _ next written
    have ready : ReceiverPathReady prog (.struct name) [] w.narrow :=
      ⟨whole.narrow.initializerValue, fun _ missing =>
        absurd missing (initializedPath_not_blank _ _ whole.narrow.initialized)⟩
    have done := grown.setReceiver loc w.narrow
    rw [Array.setIfInBounds_setIfInBounds] at done
    simp only [empty]
    exact Executes.pure ⟨rfl, written ▸ ⟨rfl, w.narrow, ready, done⟩, written ▸ kept⟩

/-- Moving from the fresh cell leaves it empty, including for a struct
with no fields. -/
theorem takeInitializerTemp {i : Nat}
    (temp : env.lookup "%init" = some ⟨⟨i, []⟩, true, .unknown, false⟩)
    (slot : m.store[i]? = some val) (whole : WholeValue prog (.struct name) val) :
    Executes (evalExpr prog fuel env (.transfer (.var "%init"))) m
      (fun w store => w = val ∧ store = m.store.setIfInBounds i val.blank) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    apply Executes.nested 1
    apply (readVariableRef temp prog n m).bindExec
    unfold take
    apply (readReceiver slot whole).bindExec
    apply (writeRoot slot val.blank).bind
    exact fun _ _ stored => Executes.pure ⟨rfl, stored⟩

/-- Cleanup visits the temporary after the ordinary parameters. As
none of them names its cell, it still holds the blank left by the move. -/
theorem cleanupInitializerTemp {i : Nat} {ps : List Param}
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (unique : ("self" :: ps.map Param.name).Nodup)
    (cells : ParamCells prog ps old rest) (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (done : InitializerPost prog name [] rest loc old (receiverEnv name loc rest) m.store)
    (fresh : old.size ≤ i) (empty : ∃ w, m.store[i]? = some w ∧ w.empty = true) :
    Executes (destroyOwned prog fuel (("%init", ⟨⟨i, []⟩, true, .unknown, false⟩) ::
      receiverEnv name loc rest)) m (fun _ => InitializerExit prog name rest loc old) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    let fd : FunDecl := ⟨"__init__", ps, .noneType, [], none, false⟩
    have ordinary := ParamCells.frame (fd := fd) .flow cells each
      (List.nodup_cons.mp unique).2 noDeinit
    obtain ⟨_, w, ready, grown⟩ := done
    have final := ParamCells.frame (fd := fd) .flow ((cells.setReceiver away w).overwrite grown)
      each (List.nodup_cons.mp unique).2 noDeinit
    rw [destroyOwned]
    apply Executes.nested 1
    simp [receiverEnv, List.append_assoc]
    apply (cleanupEach prog n rest rest.reverse (fun _ mem => List.mem_reverse.mp mem)
      final.owners m final.cleanupBindings).bind
    rintro _ state ⟨clean, confined⟩
    obtain ⟨blank, slot, moved⟩ := empty
    have present : state.store[i]? = some blank :=
      (confined.outside i (getElem?_eq_some_iff.mp slot).choose (fun b mem =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (ordinary.allocated b mem) fresh))).trans slot
    simp only [destroyRef]
    apply (inspectRoot present).bindExec
    simp only [moved, Bool.and_self, ite_true]
    exact Executes.pure ⟨w, ready, (Confined.ofOverwrites grown).trans confined, clean.borrowed⟩

/-- After the replacement, the bare return prevents any suffix from running. -/
theorem returnAfterReplacement {tail : List Stmt}
    (cleanup : ∀ k, Executes (destroyOwned prog k env) m
      (fun _ => InitializerExit prog name rest loc old)) :
    Executes (execBlock prog fuel refs env (.ret none :: tail)) m
      (fun _ _ => False) (fun _ => InitializerExit prog name rest loc old) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execBlock]
    refine Executes.bind (q := fun _ _ => False) ?_ (fun _ _ h => h.elim)
    cases n with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [execStmt]
      apply Executes.nested 1
      simp only [pure_bind]
      apply (cleanup k).noReturn.bind
      exact fun _ _ done => Executes.returned done

/-- A value return completes the receiver and cannot fall through. If
the expression reads the receiver, evaluate it before ending the old
value. Otherwise evaluate it with the receiver already cleared. -/
theorem execInitializerReturn {ps : List Param} {aliases : List Name} {tail : List Stmt}
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (unique : ("self" :: ps.map Param.name).Nodup)
    (cells : ParamCells prog ps m.store rest) (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc)
    (slot : m.store[loc]? = some val) (prior : val.empty = true ∨ WholeValue prog (.struct name) val)
    (value : ∀ state : Machine, state.store =
        (if aliasesSelf aliases e then m.store else m.store.setIfInBounds loc (clearedReceiver val)) →
      ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) state
        (fun w store => WholeValue prog (.struct name) w ∧ Overwrites rest state.store store)) :
    Executes (execBlock prog fuel refs (receiverEnv name loc rest)
      (initBody aliases (.ret (some e) :: tail))) m
      (fun _ _ => False) (fun _ => InitializerExit prog name rest loc m.store) := by
  have lt := (getElem?_eq_some_iff.mp slot).choose
  have empty : (clearedReceiver val).empty = true := by
    unfold clearedReceiver
    split
    · assumption
    · exact blank_empty _
  have lookup : (receiverEnv name loc rest).lookup "self" =
      some ⟨⟨loc, []⟩, false, .struct name, false⟩ := rfl
  cases fuel with
  | zero => exact Executes.out _ _
  | succ k =>
  cases reads : aliasesSelf aliases e
  · simp only [initBody, initStore, reads, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
    rw [execBlock]
    apply (dropInitializerReceiver (fuel := k) (refs := refs) lookup slot noDeinit prior).noReturn.bind
    rintro _ state ⟨rfl, cleared⟩
    cases k with
    | zero => exact Executes.out _ _
    | succ j =>
      rw [execBlock]
      have assign := assignInitializerReceiver (prog := prog) (e := e) (fuel := j) (refs := refs)
        (old := m.store) (m := state) (rest := rest) (keep := fun _ => True) lookup
      refine Executes.bind (assign ?_).noReturn ?_
      · intro n smaller
        apply (value state (by simpa [reads] using cleared) n (by omega)).weaken
        rintro w store ⟨whole, grown⟩
        rw [cleared] at grown
        exact ⟨whole, _, (grown.outside (by simpa using lt) away).trans
          (Array.getElem?_setIfInBounds_self_of_lt lt), empty, grown, trivial⟩
      · rintro _ next ⟨rfl, done, _⟩
        let fd : FunDecl := ⟨"__init__", ps, .noneType, [], none, false⟩
        exact returnAfterReplacement fun n => done.cleanup fd n each noDeinit unique cells away
  · simp only [initBody, initStore, reads, ite_true, List.cons_append, List.nil_append]
    rw [execBlock]
    cases k with
    | zero =>
      refine Executes.bind (q := fun _ _ => False) (Executes.out _ _) (fun _ _ h => h.elim)
    | succ j =>
    rw [execStmt_decl (by decide)]
    let tmp := fun i => ("%init", Binding.mk ⟨i, []⟩ true .unknown false) :: receiverEnv name loc rest
    have declare : Executes (declareWith (evalExpr prog j (receiverEnv name loc rest))
        (blankOf prog j .unknown) (receiverEnv name loc rest) "%init" .unknown (some e)) m
        (fun result store => ∃ base : Array Value, ∃ w, result = tmp base.size ∧
          store = base.push w ∧ WholeValue prog (.struct name) w ∧ Overwrites rest m.store base) := by
      unfold declareWith
      apply (value m (by simp [reads]) j (by omega)).bind
      rintro w state ⟨whole, grown⟩
      apply (allocRoot w.narrow state).bind
      rintro _ next ⟨rfl, pushed⟩
      exact Executes.pure ⟨_, _, rfl, pushed, whole.narrow, grown⟩
    apply (declare.nested 1).noReturn.bind
    rintro _ state ⟨base, w, rfl, pushed, whole, grown⟩
    have below := Nat.lt_of_lt_of_le lt grown.size
    have self : (tmp base.size).lookup "self" =
        some ⟨⟨loc, []⟩, false, .struct name, false⟩ := rfl
    have original : state.store[loc]? = some val := by
      simp [pushed, Array.getElem?_push, Nat.ne_of_lt below, grown.outside lt away, slot]
    rw [execBlock]
    apply (dropInitializerReceiver (fuel := j) (refs := refs) self original noDeinit prior).noReturn.bind
    rintro _ mid ⟨rfl, cleared⟩
    cases j with
    | zero => exact Executes.out _ _
    | succ i =>
    have saved : mid.store[base.size]? = some w := by
      rw [cleared, pushed, Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt below),
        Array.getElem?_push_size]
    have temp : (tmp base.size).lookup "%init" =
        some ⟨⟨base.size, []⟩, true, .unknown, false⟩ := rfl
    rw [execBlock]
    have assign := assignInitializerReceiver (prog := prog) (e := .transfer (.var "%init"))
      (fuel := i) (refs := refs) (old := m.store) (m := mid) (rest := rest)
      (keep := fun store => store[base.size]? = some w.blank) self
    refine Executes.bind (assign ?_).noReturn ?_
    · intro n _
      apply (takeInitializerTemp (fuel := n) temp saved whole).weaken
      rintro _ store ⟨rfl, moved⟩
      have priorStore := grown.setReceiver loc (clearedReceiver val)
      have preserved : Overwrites rest (base.setIfInBounds loc (clearedReceiver val)) store := by
        rw [moved, cleared, pushed]
        refine ⟨by simp, fun t bound => .inl ?_⟩
        simp only [Array.size_setIfInBounds] at bound
        rw [Array.getElem?_setIfInBounds_ne (Nat.ne_of_gt bound)]
        simp [Array.getElem?_setIfInBounds, Array.getElem?_push, Nat.ne_of_lt bound, below, Nat.lt_succ_of_lt below]
      have held := priorStore.trans preserved
      refine ⟨whole, _, (held.outside (by simpa using lt) away).trans
        (Array.getElem?_setIfInBounds_self_of_lt lt), empty, held, ?_⟩
      rw [Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt below), moved,
        Array.getElem?_setIfInBounds_self_of_lt (getElem?_eq_some_iff.mp saved).choose]
    · rintro _ next ⟨rfl, done, moved⟩
      exact returnAfterReplacement fun _ => cleanupInitializerTemp each noDeinit unique
        cells away done grown.size ⟨_, moved, blank_empty _⟩

/-- Empty structs may already be whole at entry. Clearing such a
receiver still leaves an admissible value in its cell. -/
theorem initialReceiver {sd : StructDecl} {blank : Value}
    (found : findStruct prog sd.name = some sd)
    (ready : ReceiverPathReady prog (.struct sd.name) [[]] blank)
    (empty : blank.empty = !sd.fields.isEmpty) :
    blank.empty = true ∨
      (WholeValue prog (.struct sd.name) blank ∧
        InitializerValue prog (.struct sd.name) blank.blank) := by
  by_cases zero : sd.fields = []
  · cases ready.typed with
    | uninit leaf => exact absurd rfl (leaf sd.name)
    | emptyStruct => exact .inl rfl
    | scalar scalar => cases scalar
    | struct selected fields =>
      cases selected.symm.trans found
      rw [zero] at fields
      cases fields
      exact .inr ⟨.struct found (by rw [zero]; exact .nil), .emptyStruct found zero⟩
  · exact .inl (by rw [empty, List.isEmpty_eq_false_iff.mpr zero]; rfl)

/-- For an initializer that returns a value immediately, validation
supplies the parameter names. The receiver starts empty, except for a
struct with no fields, which starts whole. In either case the expression
needs only the entry frame with the root pending. -/
theorem safeInitializerReplacement {sd : StructDecl} {fd : FunDecl} {params : List Param}
    {tail : List Stmt} (ok : checkProgram prog = .ok ()) (found : findStruct prog sd.name = some sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (body : fd.body = .ret (some e) :: tail)
    (each : ∀ p ∈ params, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog)
    (value : ∀ (state : Machine) rest loc val,
      InitializerInput prog sd.name params false [[]] rest loc val state.store →
      ∀ n < fuel, Executes (evalExpr prog n (receiverEnv sd.name loc rest) e) state
        (fun w store => WholeValue prog (.struct sd.name) w ∧ Overwrites rest state.store store)) :
    SafeInitializerBody prog sd fd fuel := by
  obtain ⟨unique, _⟩ := accepted_initializer_block ok found init
  rw [signature, List.map_cons] at unique
  intro n lt m rest loc blank cells away slot ready empty
  rw [signature, List.tail_cons] at cells
  have prior := initialReceiver found ready empty
  let completed := InitializerExit prog sd.name rest loc m.store
  simp only [initReturns, body]
  refine (runBody_of_block (ret := fun _ => completed) (done := completed)
    (post := fun _ _ => False) n ?_ (fun _ _ _ _ h => h.elim)).weaken ?_
  · intro k eq
    refine execInitializerReturn each noDeinit unique cells away slot (prior.imp_right And.left) ?_
    intro state same i lower
    have small : i < fuel := by omega
    split at same
    · exact value state rest loc blank (by rw [same]; exact ⟨cells, away, slot, ready, by simp⟩) i small
    · have typed : InitializerValue prog (.struct sd.name) (clearedReceiver blank) := by
        rcases prior with absent | ⟨whole, gone⟩
        · simpa [clearedReceiver, absent] using ready.typed
        · simpa [clearedReceiver, whole.notEmpty] using gone
      apply value state rest loc (clearedReceiver blank) _ i small
      rw [same]
      exact ⟨cells.setReceiver away _, away,
        Array.getElem?_setIfInBounds_self_of_lt (getElem?_eq_some_iff.mp slot).choose,
        .blank typed, by simp⟩
  · rintro _ _ (⟨_, done⟩ | done) <;> exact done

end MojoGrimoire.Soundness
