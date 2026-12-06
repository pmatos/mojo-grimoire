import MojoGrimoire.Soundness.ScalarCallValue

/-!
The standard library's `len`, called when the program declares no
function of that name, on an argument that reads an `Int`, a SIMD vector
of width one, or a list. A variable passed to it is read where it is;
any other argument is evaluated, with the effects of the calls in it,
and its value, a scalar, is destroyed, which changes nothing. The call
gives `1` of an `Int` and the length of a list, and nothing when it is a
statement.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The value that `len` reads of a well-typed `Int` argument is an
`Int`, and its evaluation overwrites only scalars in cells of the
variables. -/
theorem evalListArg_int {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {a : Expr}
    (fuel : Nat) (typed : ScalarTyped prog vars a .int) (runs : ScalarRuns prog vars env a .int)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    Executes (evalListArg prog fuel env a (elements := false)) m
      (fun v store => (∃ k, v = .int k) ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    cases a
    case place p =>
      obtain ⟨x, rfl⟩ := scalarPlace_var typed.scalarExpr
      simp only [evalListArg]
      apply Executes.nested 1
      generalize hint : Ty.int = t at typed
      cases typed with
      | var found scalar init =>
        have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
        obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found)
        rw [name] at lookup
        have hw := (cell.full (init trivial)).toScalar scalar
        rw [← hint] at hw
        obtain ⟨k, rfl⟩ : ∃ k, w = .int k := by cases hw; exact ⟨_, rfl⟩
        have read : ReadOnly (do readRef (← placeRef prog n env (.var x)) false) m (.int k) :=
          (readVariableRef lookup prog n m).bind (f := fun r => readRef r false) (readRoot slot hw false)
        refine read.executes.weaken ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact ⟨⟨k, rfl⟩, Overwrites.refl _ _⟩
    all_goals
      simp only [evalListArg]
      apply Executes.nested 1
      apply ((runs n m (calls.mono (Nat.le_succ n)) frame).result).bind
      rintro _ s ⟨⟨v, rfl, hv⟩, grown⟩
      have scalar := hv.scalar (.inl rfl)
      obtain ⟨k, rfl⟩ : ∃ k, v = .int k := by cases scalar; exact ⟨_, rfl⟩
      refine ((destroyScalar scalar prog n s).bind (ReadOnly.pure (Value.int k) s)).executes.weaken ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨⟨k, rfl⟩, grown⟩

/-- What the standard library's `len` reads: an `Int`, or a list. -/
def LenArg (v : Value) : Prop := (∃ k, v = .int k) ∨ ∃ es, v = .list es

/-- The standard library's `len` of an argument whose evaluation reads an
`Int` or a list gives an `Int`, or nothing when the call is a statement,
and overwrites only scalars in cells of the caller's variables. -/
theorem evalCall_len {prog : Program} {env : Env} {m : Machine} {a : Expr}
    (discard : Bool) (fuel : Nat) (noStructs : prog.structs = [])
    (builtin : findCallee prog "len" = none)
    (arg : ∀ j, fuel = j + 1 → Executes (evalListArg prog j env a (elements := false)) m
      (fun v store => LenArg v ∧ Overwrites env m.store store)) :
    Executes (evalCall prog fuel env (.call "len" [a]) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧ (discard = false → ∃ k, r = .value (.int k)) ∧
        Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    rw [evalCall]
    simp only [findStruct_nil noStructs, builtin, List.isEmpty_nil, ite_true, List.filter_nil]
    apply Executes.nested 1
    apply (arg j rfl).bind
    rintro v s0 ⟨hv, e0⟩
    have made : madeBy 0 [] [] = [] := rfl
    have none : ∀ g : Made → EvalM Unit, ([] : List Made).forM g = pure () := fun _ => rfl
    rcases hv with ⟨k, rfl⟩ | ⟨es, rfl⟩
    all_goals
      simp only [pure_bind, bind_assoc, made, dropMade, List.reverse_nil, none, Bool.and_true]
      apply (dropEmptyRead prog j env s0).bindExec
      apply (dropEmptyRead prog j env s0).bindExec
      cases discard
      · simp only [Bool.false_eq_true, ite_false, pure_bind]
        apply (dropEmptyRead prog j env s0).bindExec
        exact Executes.pure ⟨nofun, fun _ => ⟨_, rfl⟩, e0⟩
      · simp only [ite_true, bind_assoc, pure_bind]
        apply (destroy_none prog j s0).bind
        intro _ s1 e1
        apply (dropEmptyRead prog j env s1).bindExec
        exact Executes.pure ⟨fun _ => rfl, nofun, e1 ▸ e0⟩

/-- `len` of a well-typed `Int` argument reads an `Int`. -/
theorem lenArg_int {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {a : Expr}
    {fuel : Nat} (typed : ScalarTyped prog vars a .int) (runs : ScalarRuns prog vars env a .int)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    ∀ j, fuel = j + 1 → Executes (evalListArg prog j env a (elements := false)) m
      (fun v store => LenArg v ∧ Overwrites env m.store store) := fun j eq =>
  (evalListArg_int j typed runs (calls.mono (by omega)) frame).weaken fun _ _ ⟨hv, grown⟩ => ⟨.inl hv, grown⟩

/-- The standard library's `len` of an argument whose evaluation, at any
smaller fuel, reads an `Int` or a list, as a value, an operand or a
result, is an `Int`. -/
theorem ScalarEvaluation.len {prog : Program} {env : Env} {m : Machine}
    {a : Expr} {fuel : Nat} (noStructs : prog.structs = []) (builtin : findCallee prog "len" = none)
    (arg : ∀ j < fuel, Executes (evalListArg prog j env a (elements := false)) m
      (fun v store => LenArg v ∧ Overwrites env m.store store)) :
    ScalarEvaluation prog fuel env m (.call "len" [a]) .int :=
  ScalarEvaluation.ofCall noStructs fun k le => by
    cases k with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [evalResult]
      exact ((evalCall_len false n noStructs builtin fun j eq => arg j (by omega)).weaken
        fun _ _ ⟨_, value, grown⟩ => by
          obtain ⟨k, rfl⟩ := value rfl
          exact ⟨⟨_, rfl, (ScalarValue.int k).valueOf⟩, grown⟩).nested 1

end MojoGrimoire.Soundness
