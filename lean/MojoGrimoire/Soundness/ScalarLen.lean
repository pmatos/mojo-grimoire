import MojoGrimoire.Soundness.ScalarCallValue
import MojoGrimoire.Soundness.StructEval

/-!
The standard library's `len`, called when the program declares no
function of that name, on an argument that reads an `Int`, a SIMD vector
of width one, or a list (`lenOf`). A variable passed to it is read where it is;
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
    (calls : SafeCalls prog fuel) (frame : ScalarFrame prog m.store vars env) :
    Executes (evalListArg prog fuel env a (elements := false)) m
      (fun v store => (∃ k, v = .int k) ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    cases a
    case place p =>
      simp only [evalListArg]
      apply Executes.nested 1
      generalize hint : Ty.int = t at typed
      cases typed with
      | field found root param _ typed scalar =>
        obtain ⟨w, hw, read⟩ := fieldRead_run frame found root param typed scalar
        rw [← hint] at hw
        obtain ⟨k, rfl⟩ : ∃ k, w = .int k := by cases hw; exact ⟨_, rfl⟩
        refine (read n false).executes.weaken ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact ⟨⟨k, rfl⟩, Overwrites.refl _ _⟩
      | @var x _ found scalar init =>
        have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
        obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found) scalar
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

/-- The length that the standard library's `len` gives of a value: `1` of
an `Int`, a SIMD vector of width one, and the number of its elements of a
list. -/
def lenOf : Value → Option Nat
  | .int _ => some 1
  | .list es => some es.length
  | _ => none

/-- The standard library's `len` of a value that has a length gives that
length: the evaluation that gives the value, then `lenOf`, as an `Int`. -/
theorem lenOf_executes {prog : Program} {env : Env} {m : Machine} {fuel : Nat} {a : Expr}
    {P : Value → Prop}
    (length : ∀ v, P v → ∃ k, lenOf v = some k)
    (arg : Executes (evalListArg prog fuel env a (elements := false)) m
      (fun v store => P v ∧ Overwrites env m.store store)) :
    Executes (Interp.lenOf (evalListArg prog fuel env a (elements := false))) m
      (fun v store => (∃ w k, P w ∧ lenOf w = some k ∧ v = .int k) ∧
        Overwrites env m.store store) := by
  apply Executes.bind arg
  rintro w s0 ⟨hw, e0⟩
  obtain ⟨k, hk⟩ := length w hw
  cases w <;> cases hk <;> exact Executes.pure ⟨⟨_, _, hw, rfl, rfl⟩, e0⟩

/-- The standard library's `len` of an argument whose evaluation reads a
value that has a length gives the length, or nothing when the call is a
statement, and overwrites only scalars in cells of the caller's
variables. -/
theorem evalCall_len {prog : Program} {env : Env} {m : Machine} {a : Expr} {P : Value → Prop}
    (discard : Bool) (fuel : Nat) (free : structFree prog "len" = true)
    (builtin : findCallee prog "len" = none) (length : ∀ v, P v → ∃ k, lenOf v = some k)
    (arg : ∀ j < fuel, Executes (evalListArg prog j env a (elements := false)) m
      (fun v store => P v ∧ Overwrites env m.store store)) :
    Executes (evalCall prog fuel env (.call "len" [a]) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧
      (discard = false → ∃ v k, P v ∧ lenOf v = some k ∧ r = .value (.int k)) ∧
        Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    rw [evalCall]
    simp only [findStruct_free free, builtin, List.isEmpty_nil, ite_true, List.filter_nil]
    apply Executes.nested 1
    apply (lenOf_executes length (arg j (Nat.lt_succ_self j))).bind
    rintro v s0 ⟨⟨w, k, hw, hk, rfl⟩, e0⟩
    have made : madeBy 0 [] [] = [] := rfl
    have none : ∀ g : Made → EvalM Unit, ([] : List Made).forM g = pure () := fun _ => rfl
    simp only [pure_bind, bind_assoc, made, dropMade, List.reverse_nil, none, Bool.and_true]
    apply (dropEmptyRead prog j env s0).bindExec
    apply (dropEmptyRead prog j env s0).bindExec
    cases discard
    · simp only [Bool.false_eq_true, ite_false, pure_bind]
      apply (dropEmptyRead prog j env s0).bindExec
      exact Executes.pure ⟨nofun, fun _ => ⟨w, k, hw, hk, rfl⟩, e0⟩
    · simp only [ite_true, bind_assoc, pure_bind]
      apply (destroy_none prog j s0).bind
      intro _ s1 e1
      apply (dropEmptyRead prog j env s1).bindExec
      exact Executes.pure ⟨fun _ => rfl, nofun, e1 ▸ e0⟩

/-- An `Int` has the length `1`. -/
theorem lenOf_int : ∀ v : Value, (∃ n, v = .int n) → ∃ k, lenOf v = some k := by
  rintro _ ⟨n, rfl⟩
  exact ⟨1, rfl⟩

/-- The standard library's `len` of an argument whose evaluation, at any
smaller fuel, reads a value that has a length, as a value, an operand or a
result, is an `Int`. -/
theorem ScalarEvaluation.len {prog : Program} {env : Env} {m : Machine} {a : Expr} {fuel : Nat}
    {P : Value → Prop} (free : structFree prog "len" = true) (builtin : findCallee prog "len" = none)
    (length : ∀ v, P v → ∃ k, lenOf v = some k)
    (arg : ∀ j < fuel, Executes (evalListArg prog j env a (elements := false)) m
      (fun v store => P v ∧ Overwrites env m.store store)) :
    ScalarEvaluation prog fuel env m (.call "len" [a]) .int :=
  ScalarEvaluation.ofCall free fun k le => by
    cases k with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [evalResult]
      exact ((evalCall_len false n free builtin length fun j lt => arg j (by omega)).weaken
        fun _ _ ⟨_, value, grown⟩ => by
          obtain ⟨_, k, -, -, rfl⟩ := value rfl
          exact ⟨⟨_, rfl, (ScalarValue.int k).valueOf⟩, grown⟩).nested 1

end MojoGrimoire.Soundness
