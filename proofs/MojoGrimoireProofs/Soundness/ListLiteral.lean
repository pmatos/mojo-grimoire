import MojoGrimoireProofs.Soundness.PlainValue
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

/-- A scalar expression is the same operand where a literal would be built
at once, since it is no literal. -/
theorem evalOperand_standing {prog : Program} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ScalarTyped prog vars e t) (n : Nat) (env : Env) (standing : Bool) :
    evalOperand prog n env e standing = evalOperand prog n env e := by
  cases n with
  | zero => rfl
  | succ n => cases typed <;> simp only [evalOperand, lateElem, Expr.asTransfer]

/-- Evaluating scalar expressions of the type `u`, from left to right,
gives for each an operand of the type in the store the last one leaves,
and overwrites the store for the variables. None raises, so no operand is
left to die. -/
theorem operandsScalar {prog : Program} {vars : List VarState} {env : Env} {fuel : Nat} {u : Ty}
    {building : Bool} (calls : SafeCalls prog fuel) (es : List Expr) (m : Machine)
    (frame : ScalarFrame prog m.store vars env building) (typed : ∀ e ∈ es, ScalarTyped prog vars e u) (value : ValueTy u)
    (standing : Bool := false) :
    RunsAs (operandsReleasing env (evalOperand prog fuel env · standing) es) m
      (fun os s => os.length = es.length ∧ (∀ o ∈ os, OperandAt s.store u o) ∧ Overwrites env m.store s.store) := by
  have go : ∀ (es : List Expr) (made : List (Operand × Expr)) (m : Machine), ScalarFrame prog m.store vars env building →
      (∀ e ∈ es, ScalarTyped prog vars e u) → (∀ o ∈ made, OperandAt m.store u o.1) →
      RunsAs (operandsReleasing.go env (evalOperand prog fuel env · standing) es made) m
        (fun os s => os.length = made.length + es.length ∧ (∀ o ∈ os, OperandAt s.store u o) ∧
          Overwrites env m.store s.store) := by
    intro es
    induction es with
    | nil => exact fun made m _ _ held => RunsAs.pure ⟨by simp, fun o mem => by
        obtain ⟨x, among, rfl⟩ := List.mem_map.mp mem; exact held x (List.mem_reverse.mp among), Overwrites.refl _ _⟩
    | cons e rest ih =>
      intro made m frame typed held
      simp only [operandsReleasing.go, evalOperand_standing (typed e (.head _))]
      refine (evalScalarTyped (typed e (.head _)) value fuel m calls frame).operand.runs.releasing.bind fun o s ⟨first, grown⟩ => ?_
      refine (ih ((o, e) :: made) s (frame.overwrite grown) (fun x mem => typed x (.tail _ mem)) fun y mem => ?_).weaken
        fun os s' ⟨len, all, more⟩ => ⟨by simp only [List.length_cons] at len ⊢; omega, all, grown.trans more⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact first
      · exact (held y mem).overwrite grown
  simpa [operandsReleasing] using go es [] m frame typed (by simp)

/-- Read a scalar literal from the current store in element order.
Each element is narrowed on entering the list, and moving it there has no
effect. -/
theorem readScalarLiteral {u : Ty} {os : List Operand} (prog : Program) (fuel : Nat)
    (env : Env) (t : Option Ty) (m : Machine) (elem : u = .int ∨ u = .bool)
    (typed : ∀ o ∈ os, OperandAt m.store u o) :
    let v := Value.packed ((os.map (operandValue m.store)).map Value.narrow)
    ReadOnly (Interp.literalOf prog fuel (evaluators prog fuel env) t os) m v ∧ LocalValue (.list u) v := by
  have scalar : ∀ w ∈ os.map (operandValue m.store), ScalarValue u w := fun w mem => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp mem
    exact (typed o ho).value elem
  have load : ∀ o ∈ os, ReadOnly ((evaluators prog fuel env).load o) m (operandValue m.store o) := fun o mem => by
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ k => exact (typed o mem).loadExact prog k env
  generalize evaluators prog fuel env = ev at load ⊢
  have read := loadFirst_read Operand.literalRank (fun o => do
      let v ← ev.load o
      if o matches .moved _ true then movedElement prog fuel ev t v else pure v) (operandValue m.store) os
    m (fun o mem => (load o mem).bind (by
      have pick : ∀ b : Bool, ReadOnly
          (if b = true then movedElement prog fuel ev t (operandValue m.store o) else pure (operandValue m.store o)) m
          (operandValue m.store o)
        | false => ReadOnly.pure _ m
        | true => movedScalar ((typed o mem).value elem) prog fuel ev _ m
      exact pick _)) (fun o _ => by
      unfold Operand.literalRank
      split <;> simp)
  have moves := ReadOnly.mapM (fun v : Value => movedElement prog fuel ev t v.narrow) Value.narrow m
    (os.map (operandValue m.store)) fun w mem => movedScalar (scalar w mem).narrow prog fuel ev _ m
  refine ⟨read.bind (moves.bind (ReadOnly.pure _ _)), .list elem (Storage.Counted.ofList _) fun w mem => ?_⟩
  rw [Storage.toList_ofList] at mem
  obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp mem
  obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw1
  exact (scalar w0 hw0).narrow.narrow

/-- A list literal of scalar elements of the type `u` gives a list of
scalars of the type, and overwrites the store for the variables. -/
theorem evalListLiteral {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {u : Ty}
    {es : List Expr} {fuel : Nat} (frame : ScalarFrame prog m.store vars env) (elem : u = .int ∨ u = .bool)
    (typed : ∀ e ∈ es, ScalarTyped prog vars e u) (calls : SafeCalls prog fuel)
    (standing : Bool := false) :
    Executes (evalExpr prog fuel env (.list (.list u) es) standing) m
      (fun v store => LocalValue (.list u) v ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [evalExpr]
    apply RunsAs.executes
    apply RunsAs.nested 1
    refine (operandsScalar (calls.mono (Nat.le_succ n)) es m frame typed
      (by rcases elem with h | h <;> simp [ValueTy, h]) _).bind fun os s ⟨_, all, grown⟩ => ?_
    obtain ⟨read, value⟩ := readScalarLiteral prog n env _ s elem all
    exact read.runs.weaken fun _ _ ⟨eq, same⟩ => by subst_vars; exact ⟨value, grown⟩

end MojoGrimoire.Soundness
