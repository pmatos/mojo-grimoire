import MojoGrimoireProofs.Soundness.InitializerTemp
import MojoGrimoireProofs.Soundness.InitializerEntry
import MojoGrimoireProofs.Soundness.InitializerRun
import MojoGrimoireProofs.Soundness.StructConstruct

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

/-- A value return completes the receiver and cannot fall through. If
the expression reads the receiver, evaluate it before ending the old
value. Otherwise evaluate it with the receiver already cleared. -/
theorem execInitializerReturn {ps : List Param} {aliases : List Name} {tail : List Stmt}
    (plain : PlainValue e ∧ NoLiteral e)
    (each : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (structs : PlainStructs prog) (unique : (frameMark.1 :: "self" :: ps.map Param.name).Nodup)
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
  have awayNamed : ∀ b ∈ named rest, b.2.ref.loc ≠ loc := fun b mem => away b (mem_of_named mem)
  have empty : (clearedReceiver val).empty = true := by
    unfold clearedReceiver
    split
    · assumption
    · exact blank_empty _
  have lookup : (receiverEnv name loc rest).lookup "self" =
      some ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩ := rfl
  cases fuel with
  | zero => exact Executes.out _ _
  | succ k =>
  cases reads : aliasesSelf aliases e
  · have other : assignsSelf (.var "self") e = false := by
      cases itself : assignsSelf (.var "self") e with
      | false => rfl
      | true => obtain ⟨rfl, -⟩ := plain.1.self itself; simp [aliasesSelf, exprReads, placeReads] at reads
    simp only [initBody, initStore, reads, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
    rw [execBlock]
    apply (dropInitializerReceiver (fuel := k) (refs := refs) lookup slot noDeinit prior).unwindQuiet.bind
    rintro _ state ⟨rfl, cleared⟩
    cases k with
    | zero => exact Executes.out _ _
    | succ j =>
      rw [execBlock]
      have assign := assignInitializerReceiver (prog := prog) (e := e) (fuel := j) (refs := refs)
        (old := m.store) (m := state) (rest := rest) (keep := fun _ => True) structs (plain.1.assign _) other lookup
      refine Executes.bind (assign ?_).unwindQuiet ?_
      · intro n smaller
        rw [plain.1.standing plain.2]
        apply (value state (by simpa [reads] using cleared) n (by omega)).weaken
        rintro w store ⟨whole, grown⟩
        rw [cleared] at grown
        exact ⟨whole, _, (grown.outside (by simpa using lt) awayNamed).trans
          (Array.getElem?_setIfInBounds_self_of_lt lt), empty, grown, trivial⟩
      · rintro _ next ⟨rfl, done, _⟩
        let fd : FunDecl := ⟨"__init__", ps, .noneType, [], none, false⟩
        exact returnAfterReplacement (done.finish fd each noDeinit structs unique cells away)
          fun b mem owned k t held => held.destroys (owned_receiverEnv mem owned) owned k t
  · simp only [initBody, initStore, reads, ite_true, List.cons_append, List.nil_append]
    rw [execBlock]
    cases k with
    | zero =>
      refine Executes.bind (q := fun _ _ => False) (Executes.out _ _) (fun _ _ h => h.elim)
    | succ j =>
    rw [execStmt_decl (by decide) (fun _ eq => by cases eq; exact plain.1)]
    let tmp := fun i => ("%init", Binding.mk ⟨i, []⟩ true .unknown false none) :: receiverEnv name loc rest
    have declare : Executes (declareWith (fun e => do
          movedFrom prog j (evaluators prog j (receiverEnv name loc rest)) e (← evalExpr prog j (receiverEnv name loc rest) e true))
        (blankOf prog j .unknown) (receiverEnv name loc rest) "%init" .unknown (some e)) m
        (fun result store => ∃ base : Array Value, ∃ w, result = tmp base.size ∧
          store = base.push w ∧ WholeValue prog (.struct name) w ∧ Overwrites rest m.store base) := by
      simp only [declareWith, plain.1.moved, bind_pure, plain.1.standing plain.2]
      apply (value m (by simp [reads]) j (by omega)).bind
      rintro w state ⟨whole, grown⟩
      apply (allocRoot w.narrow state).bind
      rintro _ next ⟨rfl, pushed⟩
      exact Executes.pure ⟨_, _, rfl, pushed, whole.narrow, grown⟩
    apply (declare.nested 1).unwindQuiet.bind
    rintro _ state ⟨base, w, rfl, pushed, whole, grown⟩
    have below := Nat.lt_of_lt_of_le lt grown.size
    have self : (tmp base.size).lookup "self" =
        some ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩ := rfl
    have original : state.store[loc]? = some val := by
      simp [pushed, Array.getElem?_push, Nat.ne_of_lt below, grown.outside lt awayNamed, slot]
    rw [execBlock]
    apply (dropInitializerReceiver (fuel := j) (refs := refs) self original noDeinit prior).unwindQuiet.bind
    rintro _ mid ⟨rfl, cleared⟩
    cases j with
    | zero => exact Executes.out _ _
    | succ i =>
    have saved : mid.store[base.size]? = some w := by
      rw [cleared, pushed, Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt below),
        Array.getElem?_push_size]
    have temp : (tmp base.size).lookup "%init" =
        some ⟨⟨base.size, []⟩, true, .unknown, false, none⟩ := rfl
    rw [execBlock]
    have assign := assignInitializerReceiver (prog := prog) (e := .transfer (.var "%init"))
      (fuel := i) (refs := refs) (old := m.store) (m := mid) (rest := rest)
      (keep := fun store => store[base.size]? = some w.blank) structs rfl rfl self
    refine Executes.bind (assign ?_).unwindQuiet ?_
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
      refine ⟨whole, _, (held.outside (by simpa using lt) awayNamed).trans
        (Array.getElem?_setIfInBounds_self_of_lt lt), empty, held, ?_⟩
      rw [Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt below), moved,
        Array.getElem?_setIfInBounds_self_of_lt (getElem?_eq_some_iff.mp saved).choose]
    · rintro _ next ⟨rfl, done, moved⟩
      let fd : FunDecl := ⟨"__init__", ps, .noneType, [], none, false⟩
      have ordinary := ParamCells.frame (fd := fd) .flow cells each
        (List.nodup_cons.mp (List.nodup_cons.mp unique).2).2 noDeinit structs
      have allocated : ∀ b ∈ rest, b.2.ref.loc < base.size := fun b mem =>
        Nat.lt_of_lt_of_le (ordinary.allocated b (cells.named.symm ▸ mem)) grown.size
      exact (returnAfterReplacement (kept := fun store => InitializerExit prog name rest loc m.store store ∧
          TempCleared base.size store)
        ⟨done.finish fd each noDeinit structs unique cells away, _, moved, blank_empty _⟩
        fun b mem owned k t held => cleanupInitializerTemp allocated mem owned held).mono
          (fun _ _ h => h) (fun _ _ h => h.1)

/-- Empty structs may already be whole at entry. Clearing such a
receiver still leaves an admissible value in its cell. -/
theorem initialReceiver {sd : StructDecl} {blank : Value}
    (found : Check.Declares prog sd.name sd)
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
    {tail : List Stmt} (plain : PlainValue e ∧ NoLiteral e) (ok : checkProgram prog = .ok ()) (found : Check.Declares prog sd.name sd)
    (init : sd.init = some fd) (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: params)
    (body : fd.body = .ret (some e) :: tail)
    (each : ∀ p ∈ params, scalarParam p = true ∨ structParam prog p = true)
    (noDeinit : NoDeinit prog) (structs : PlainStructs prog)
    (value : ∀ (state : Machine) rest loc val,
      InitializerInput prog sd.name params false [[]] rest loc val state.store →
      ∀ n < fuel, Executes (evalExpr prog n (receiverEnv sd.name loc rest) e) state
        (fun w store => WholeValue prog (.struct sd.name) w ∧ Overwrites rest state.store store)) :
    SafeInitializerBody prog sd fd fuel := by
  obtain ⟨unique, _⟩ := accepted_initializer_block structs ok found init (by
    rw [signature]
    exact List.forall_mem_cons.mpr ⟨rfl, fun p mem => plainParam (each p mem)⟩)
  rw [signature, List.map_cons] at unique
  intro n lt m rest loc blank cells away slot ready empty
  rw [signature, List.tail_cons] at cells
  have prior := initialReceiver found ready empty
  let completed := InitializerExit prog sd.name rest loc m.store
  simp only [initReturns, body]
  refine (runBody_of_block (ret := fun _ => completed) (done := completed)
    (post := fun _ _ => False) n ?_ (fun _ _ _ _ h => h.elim)).weaken ?_
  · intro k eq
    refine execInitializerReturn plain each noDeinit structs
      (markedNames (fun p mem => structs.unmarkedInit sd found.mem fd init p
        (by rw [signature]; exact List.mem_cons_of_mem _ mem)) unique) cells away slot (prior.imp_right And.left) ?_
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
  · rintro _ _ (⟨_, w, ready, held, bindings, _⟩ | ⟨w, ready, held, bindings, _⟩) <;>
      exact ⟨w, ready, held, bindings.borrowed⟩

end MojoGrimoire.Soundness
