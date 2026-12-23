import MojoGrimoireProofs.Soundness.StructConstruct

/-!
Fieldwise construction in the value of an initializer assignment. Each
argument and its later load are read-only in the same machine, so the
receiver may still have blank fields when the construction is evaluated.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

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
