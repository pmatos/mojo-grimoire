import MojoGrimoireProofs.Soundness.ScalarPrint

/-!
A list literal of scalar elements, `[e₁, …, eₙ]` of the type `List[u]`,
or `List[u]()` when it has none. Its elements are evaluated left to
right, each from the machine the one before it leaves, then read, and it
gives the list of the values read. An element may call a function, which
may overwrite the scalars of variables passed `mut`, so an element
located before the call is read with the value the call leaves.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- Evaluating scalar expressions of the type `u`, from left to right,
gives for each an operand of the type in the store the last one leaves,
and overwrites the store for the variables. -/
theorem operandsScalar {prog : Program} {vars : List VarState} {env : Env} {fuel : Nat} {u : Ty}
    {building : Bool}
    (calls : SafeCalls prog fuel) :
    ∀ (es : List Expr) (m : Machine), ScalarFrame prog m.store vars env building →
      (∀ e ∈ es, ScalarTyped prog vars e u) → ValueTy u →
      RunsAs (es.mapM (evalOperand prog fuel env)) m
        (fun os s => os.length = es.length ∧ (∀ o ∈ os, OperandAt s.store u o) ∧ Overwrites env m.store s.store)
  | [], _, _, _, _ => RunsAs.pure ⟨rfl, by simp, Overwrites.refl _ _⟩
  | e :: rest, m, frame, typed, value => by
    rw [List.mapM_cons]
    refine (evalScalarTyped (typed e (.head _)) value fuel m calls frame).operand.runs.bind
      fun o s ⟨first, grown⟩ => ?_
    refine (operandsScalar calls rest s (frame.overwrite grown) (fun x mem => typed x (.tail _ mem)) value).bind
      fun os s' ⟨len, all, more⟩ => RunsAs.pure ⟨by simp [len], fun y mem => ?_, grown.trans more⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first.overwrite more
    · exact all y mem

/-- Read a scalar literal from the current store in element order.
Each element is narrowed on entering the list. -/
theorem readScalarLiteral {u : Ty} {os : List Operand} (prog : Program) (fuel : Nat)
    (env : Env) (m : Machine) (elem : u = .int ∨ u = .bool)
    (typed : ∀ o ∈ os, OperandAt m.store u o) :
    let v := Value.list ((os.map (operandValue m.store)).map Value.narrow)
    ReadOnly (literalValue (loadOperand prog fuel env) os) m v ∧ LocalValue (.list u) v := by
  have read := loadFirst_read Operand.literalRank (loadOperand prog fuel env) (operandValue m.store) os
    m (fun o mem => (typed o mem).loadExact prog fuel env) (fun o _ => by
      cases o <;> simp [Operand.literalRank])
  refine ⟨read.bind (ReadOnly.pure _ _), .list elem fun w mem => ?_⟩
  obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp mem
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hw0
  exact ((typed o ho).value elem).narrow

/-- A list literal of scalar elements of the type `u` gives a list of
scalars of the type, and overwrites the store for the variables. -/
theorem evalListLiteral {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {u : Ty}
    {es : List Expr} {fuel : Nat} (frame : ScalarFrame prog m.store vars env) (elem : u = .int ∨ u = .bool)
    (typed : ∀ e ∈ es, ScalarTyped prog vars e u) (calls : SafeCalls prog fuel) :
    Executes (evalExpr prog fuel env (.list (.list u) es)) m
      (fun v store => LocalValue (.list u) v ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [evalExpr]
    apply RunsAs.executes
    apply RunsAs.nested 1
    refine (operandsScalar (calls.mono (Nat.le_succ n)) es m frame typed
      (by rcases elem with h | h <;> simp [ValueTy, h])).bind fun os s ⟨_, all, grown⟩ => ?_
    obtain ⟨read, value⟩ := readScalarLiteral prog n env s elem all
    exact read.runs.weaken fun _ _ ⟨eq, same⟩ => by subst_vars; exact ⟨value, grown⟩

end MojoGrimoire.Soundness
