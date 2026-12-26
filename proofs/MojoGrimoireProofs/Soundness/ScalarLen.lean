import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.StructEval

/-!
The standard library's `len`, called when the program declares no
function of that name, on an argument that reads an `Int`, a SIMD vector
of width one, or a list (`lenOf`). A place passed to it is read at its location;
any other argument is evaluated, with the effects of the calls in it,
and its value, a scalar, is destroyed, which changes nothing. The call
gives `1` of an `Int` and the length of a list, and nothing when it is a
statement.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A scalar argument of `len` yields an integer. The place case uses the
located operand and reads the scalar without requiring any list elements. -/
theorem evalListArg_int {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {m : Machine} {a : Expr}
    (fuel : Nat) (runs : ScalarRunsAt prog ctx vars env a .int)
    (calls : ctx.ready fuel) (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (evalListArg prog fuel env a (elements := false)) m
      (fun v store => (∃ k, v = .int k ∨ v = .intLit k) ∧ OverwritesAt ctx.fields env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    cases a
    case place p =>
      have operand := (runs (n + 1) m calls frame).operand
      rw [evalOperand_place] at operand
      have located := (operand.unnested 1).unmap Operand.ofResult
      rw [evalListArg]
      apply Executes.nested 1
      refine located.bind fun r state ⟨located, grown⟩ => ?_
      cases r with
      | value v =>
        cases located with
        | val typed => exact Executes.pure ⟨(typed.scalar (.inl rfl)).int_cases, grown⟩
      | ref r =>
        cases located with
        | loc slot part typed =>
          exact (readPart slot part typed false).executes.weaken
            fun _ _ ⟨eq, same⟩ => ⟨eq ▸ typed.int_cases, same ▸ grown⟩
    all_goals
      simp only [evalListArg]
      apply Executes.nested 1
      apply ((runs n m (ctx.mono calls (Nat.le_succ n)) frame).result).bind
      rintro _ s ⟨⟨v, rfl, hv⟩, grown⟩
      have scalar := hv.scalar (.inl rfl)
      obtain ⟨k, hk⟩ := scalar.int_cases
      refine ((destroyScalar scalar prog n s).bind (ReadOnly.pure v s)).executes.weaken ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨⟨k, hk⟩, grown⟩

/-- The length that the standard library's `len` gives of a value: `1` of
an `Int`, a SIMD vector of width one, and the number of its elements of a
list. -/
def lenOf : Value → Option Nat
  | .int _ | .intLit _ => some 1
  | .list es _ => some es.length
  | _ => none

/-- The standard library's `len` of a value that has a length gives that
length: the evaluation that gives the value, then `lenOf`, as an `Int`. -/
theorem lenOf_executes {fields : List Ref} {prog : Program} {env : Env} {m : Machine} {fuel : Nat} {a : Expr}
    {P : Value → Prop}
    (length : ∀ v, P v → ∃ k, lenOf v = some k)
    (arg : Executes (evalListArg prog fuel env a (elements := false)) m
      (fun v store => P v ∧ OverwritesAt fields env m.store store)) :
    Executes (Interp.lenOf (evalListArg prog fuel env a (elements := false))) m
      (fun v store => (∃ w k, P w ∧ lenOf w = some k ∧ v = .int k) ∧
        OverwritesAt fields env m.store store) := by
  apply Executes.bind arg
  rintro w s0 ⟨hw, e0⟩
  obtain ⟨k, hk⟩ := length w hw
  cases w <;> cases hk <;> exact Executes.pure ⟨⟨_, _, hw, rfl, rfl⟩, e0⟩

/-- The standard library's `len` of an argument whose evaluation reads a
value that has a length gives the length, or nothing when the call is a
statement, and overwrites only scalars in cells of the caller's
variables. -/
theorem evalCall_len {fields : List Ref} {prog : Program} {env : Env} {m : Machine} {a : Expr} {P : Value → Prop}
    (discard : Bool) (fuel : Nat) (free : structFree prog "len" = true)
    (builtin : findCallee prog "len" = none) (length : ∀ v, P v → ∃ k, lenOf v = some k)
    (arg : ∀ j < fuel, Executes (evalListArg prog j env a (elements := false)) m
      (fun v store => P v ∧ OverwritesAt fields env m.store store)) :
    Executes (evalCall prog fuel env (.call "len" [a]) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧
      (discard = false → ∃ v k, P v ∧ lenOf v = some k ∧ r = .value (.int k)) ∧
        OverwritesAt fields env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    have temps : callTemps (.call "len" [a]) [] = ⟨[], []⟩ := rfl
    have lateNone (backs : Bool) : lateDrops backs [] = ([], []) := by cases backs <;> rfl
    have turns : calleeTurns "len" = ([], "len") := by simp [calleeTurns, len_ordinary.turns]
    rw [evalCall]
    simp only [temps, diesFirst_library len_ordinary free builtin, Bool.and_true, List.filter_nil, lateNone, callEnds, turns, len_ordinary.struct, findStruct_free len_ordinary free, builtin]
    apply Executes.nested 1
    have library := len_ordinary.library
    have hash : Check.hashSig "len" = none := by
      cases h : Check.hashSig "len" <;> simp_all
    rw [hash] at library
    have table : Check.tableSig "len" = none := by
      cases h : Check.tableSig "len" <;> simp_all
    rw [table] at library
    have number : Check.numberSig "len" = none := by
      cases h : Check.numberSig "len" <;> simp_all
    rw [number] at library
    have input : Check.inputSig "len" = none := by
      cases h : Check.inputSig "len" <;> simp_all
    have plain : builtinResult prog j (loadGetter prog j env) env "len" [a] (evalRef prog j env) (fun x => evalListArg prog j env x false)
        (evalArgs prog j env) (loadArgs prog j env) (dropAll prog j env [])
        (Interp.finishCall (destroy prog j) (dropAll prog j env) [] [] discard ⟨[], []⟩ [] 0) = (do
          let v ← Interp.lenOf (evalListArg prog j env a false)
          (dropAll prog j env [] *>
            Interp.finishCall (destroy prog j) (dropAll prog j env) [] [] discard ⟨[], []⟩ [] 0 [] (pure .none) [])
          pure (.value v)) := by
      unfold builtinResult
      rw [len_ordinary.string, len_ordinary.inPlace, hash, table, number, input, len_ordinary.vectorCall]
      generalize Check.stringSig "len" = sig
      generalize Check.numInPlaceOp "len" = op
      rcases op with _ | ⟨_, _, _⟩ <;> rfl
    have writes : Check.writesText "len" = false := by decide +kernel
    split
    all_goals try (exfalso; simp_all; done)
    rw [plain]
    have run : Executes (do
        let v ← Interp.lenOf (evalListArg prog j env a false)
        (dropAll prog j env [] *>
          Interp.finishCall (destroy prog j) (dropAll prog j env) [] [] discard ⟨[], []⟩ [] 0 [] (pure .none) [])
        pure (Result.value v)) m (fun r store => (∃ v k, P v ∧ lenOf v = some k ∧ r = .value (.int k)) ∧
          OverwritesAt fields env m.store store) := by
      refine (lenOf_executes length (arg j (Nat.lt_succ_self j))).bind ?_
      rintro v s0 ⟨⟨w, k, hw, hk, rfl⟩, e0⟩
      rw [seqRight_eq_bind]
      refine Executes.bind ((dropEmptyRead prog j env s0).bindExec (finishNone prog j env discard s0)) ?_
      rintro _ s1 e1
      exact Executes.pure ⟨⟨w, k, hw, hk, rfl⟩, e1 ▸ e0⟩
    refine run.bind fun r s ⟨⟨v, k, hv, hk, eq⟩, grown⟩ => ?_
    subst eq
    refine (dropEmptyRead prog j env s).bindExec (Executes.pure ⟨?_, ?_, grown⟩)
    · rintro rfl; rfl
    · rintro rfl; exact ⟨v, k, hv, hk, rfl⟩

/-- An `Int` has the length `1`. -/
theorem lenOf_int : ∀ v : Value, (∃ n, v = .int n ∨ v = .intLit n) → ∃ k, lenOf v = some k := by
  rintro _ ⟨n, rfl | rfl⟩ <;> exact ⟨1, rfl⟩

/-- The standard library's `len` of an argument whose evaluation, at any
smaller fuel, reads a value that has a length, as a value, an operand or a
result, is an `Int`. -/
theorem ScalarEvaluation.len {fields : List Ref} {prog : Program} {env : Env} {m : Machine} {a : Expr} {fuel : Nat}
    {P : Value → Prop} (free : structFree prog "len" = true) (builtin : findCallee prog "len" = none)
    (length : ∀ v, P v → ∃ k, lenOf v = some k)
    (arg : ∀ j < fuel, Executes (evalListArg prog j env a (elements := false)) m
      (fun v store => P v ∧ OverwritesAt fields env m.store store)) :
    ScalarEvaluationAt fields prog fuel env m (.call "len" [a]) .int :=
  ScalarEvaluation.ofCall free fun n lt =>
    (evalCall_len false (n + 1) free builtin length fun j small => arg j (Nat.lt_trans small lt)).weaken
      fun _ _ ⟨_, value, grown⟩ => by
        obtain ⟨_, k, -, -, rfl⟩ := value rfl
        exact ⟨⟨_, rfl, (ScalarValue.int k).valueOf⟩, grown⟩

end MojoGrimoire.Soundness
