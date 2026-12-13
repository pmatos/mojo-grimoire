import MojoGrimoireProofs.Soundness.StructConstruct

/-!
Fieldwise construction in the value of an initializer assignment. Each
argument and its later load are read-only in the same machine, so the
receiver may still have blank fields when the construction is evaluated.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Evaluating the arguments of a fieldwise construction leaves one
readable operand per field, in order, and preserves the machine. -/
theorem initializerOperands {prog : Program} {n : Nat} {env : Env} {m : Machine} :
    ∀ (args : List Expr) (tys : List Ty), args.length = tys.length →
      (∀ a t, (a, t) ∈ args.zip tys → ∃ o v, ReadOnly (evalOperand prog n env a) m o ∧
        ReadOnly (loadOperand prog n env o) m v ∧ WholeValue prog t v) →
      Gives (args.mapM (evalOperand prog n env)) m (fun os => os.length = tys.length ∧
        ∀ p ∈ os.zip tys, ∃ v, WholeValue prog p.2 v ∧ ReadOnly (loadOperand prog n env p.1) m v)
  | [], [], _, _ => Gives.pure m ⟨rfl, by simp⟩
  | [], _ :: _, len, _ | _ :: _, [], len, _ => by simp at len
  | a :: args, t :: tys, len, each => by
    obtain ⟨o, v, eval, load, whole⟩ := each a t (.head _)
    obtain ⟨os, ⟨size, later⟩, rest⟩ := initializerOperands args tys (by simpa using len)
      (fun b u mem => each b u (.tail _ mem))
    rw [List.mapM_cons]
    refine ⟨o :: os, ⟨by simp [size], fun p hp => ?_⟩, eval.bind (rest.bind (ReadOnly.pure _ _))⟩
    rcases List.mem_cons.mp hp with rfl | mem
    · exact ⟨v, whole, load⟩
    · exact later p mem

/-- A fieldwise construction with read-only operands gives a whole
value and changes nothing, including any parts of the receiver. -/
theorem initializerConstruct {prog : Program} {S : Name} {sd : StructDecl} {args : List Expr}
    {m : Machine} {env : Env} (found : findStruct prog S = some sd) (noInit : sd.init = none)
    (len : args.length = sd.fields.length)
    (each : ∀ a t, (a, t) ∈ args.zip (sd.fields.map (·.2)) → ∀ n, ∃ o v,
      ReadOnly (evalOperand prog n env a) m o ∧ ReadOnly (loadOperand prog n env o) m v ∧
      WholeValue prog t v) (fuel : Nat) :
    Gives (evalExpr prog fuel env (.call S args)) m (WholeValue prog (.struct S)) := by
  let n := fuel - 3
  obtain ⟨os, ⟨size, values⟩, evaluated⟩ := initializerOperands args (sd.fields.map (·.2))
    (by simpa using len) (fun a t mem => each a t mem n)
  obtain ⟨vs, whole, loads⟩ := readFieldValues found size values
  let result := Value.struct sd.name ((sd.fields.zip vs).map fun x => (x.1.fst, x.snd.narrow))
  have call : ReadOnly (evalCall prog (n + 1) env (.call S args) [] [] [] false) m (.value result) := by
    simp only [evalCall, found, noInit, List.isEmpty_nil, ite_true, List.filter_nil, Bool.false_and,
      Bool.false_eq_true, ite_false, dropMade, madeBy, writeBacks]
    have drop := dropEmptyRead prog n env m
    have returned := ReadOnly.pure (Result.value result) m
    exact (evaluated.bind (loads.bind (drop.bind ((drop.bind (ReadOnly.pure () m)).bind
      (returned.bind (drop.bind returned)))))).nested 1
  refine ⟨result, whole, ?_⟩
  have asExpr : ∀ k, ReadOnly (evalCall prog (k - 3 + 1) env (.call S args) [] [] [] false) m
      (.value result) → ReadOnly (evalExpr prog k env (.call S args)) m result := by
    rintro (_ | k) run
    · exact ReadOnly.out _ _
    change ReadOnly (nested 1 (evalResult prog k env (.call S args) >>= Result.read)) m result
    apply ReadOnly.nested
    refine ReadOnly.bind (a := Result.value result) ?_ (ReadOnly.pure _ _)
    cases k with
    | zero => exact ReadOnly.out _ _
    | succ k =>
      change ReadOnly (nested 1 (evalCall prog k env (.call S args) [] [] [] false)) m _
      apply ReadOnly.nested
      cases k with
      | zero => exact ReadOnly.out _ _
      | succ _ => exact run
  exact asExpr fuel call

end MojoGrimoire.Soundness
