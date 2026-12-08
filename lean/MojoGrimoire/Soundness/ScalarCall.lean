import MojoGrimoire.Soundness.ListLen
import MojoGrimoire.Soundness.ScalarPrintValue
import MojoGrimoire.Soundness.ScalarScope
import MojoGrimoire.Soundness.StructCallCheck

/-!
An expression statement evaluates its expression and discards the result.
Calls, `len` and `print` included, still run in the mode that discards
their result, and other scalar expressions evaluate normally before their
value is destroyed. When every function is safe to call with less fuel,
any writes replace scalars of the caller's variables with scalars of the
same types. The frame holds after the statement.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- An expression statement keeps the scope and the expression's scalar
writes, when evaluating and discarding the expression returns a value of
its type and only makes those writes. -/
theorem execExprStmt {prog : Program} {e refs env m fuel t}
    (evaluated : ∀ k < fuel, Executes (evalResult prog k env e true) m
      (fun r store => Returns t r ∧ Overwrites env m.store store)) :
    Executes (execStmt prog fuel refs env (.expr e)) m
      (fun env' store => env' = env ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt]
    apply Executes.nested 1
    apply (evaluated n (Nat.lt_succ_self n)).bind
    rintro r s ⟨returned, grown⟩
    obtain ⟨v, rfl, typed⟩ := returned
    simp only [Result.read, pure_bind]
    apply (destroy_returned (r := .value v) ⟨v, rfl, typed⟩ prog n s).bind
    intro _ _ same
    exact Executes.pure ⟨rfl, same ▸ grown⟩

/-- A call statement keeps the caller's variables, and the types of their cells. -/
theorem RunsStmt.call {prog : Program} {res : Ty} {vars : List VarState} {f : Name} {args : List Expr}
    {t : Ty} (typed : ScalarTyped prog vars (.call f args) t) (free : structFree prog f = true) :
    RunsStmt prog res vars vars true (.expr (.call f args)) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  have discarded : ∀ k < fuel, Executes (evalCall prog k env (.call f args) [] [] [] true) m
      (fun r store => r = .value .none ∧ Overwrites env m.store store) := by
    intro k lt
    cases typed with
    | call callee _ _ arity typedArgs places exclusive =>
      have argsRun : ArgsRun prog vars env _ args := ⟨arity, fun a mem => by
          obtain ⟨prm, hp⟩ := exists_zip_of_mem_left arity mem
          exact (typedArgs a prm hp).shape,
        typedArgs, fun a prm hp => evalTyped (typedArgs a prm hp), places, exclusive⟩
      exact (evalCall_returns true callee argsRun (calls.mono (Nat.le_of_lt lt)) frame).weaken
        fun _ _ ⟨discarded, _, grown⟩ => ⟨discarded rfl, grown⟩
    | len free builtin _ arg =>
      exact (evalCall_len true k free builtin lenOf_int fun j less => evalListArg_int j arg
        (evalScalarTyped arg (.inl rfl)) (calls.mono (by omega)) frame).weaken fun _ _ ⟨discarded, _, grown⟩ => ⟨discarded rfl, grown⟩
    | lenList free builtin _ found list init =>
      obtain ⟨_, es, -, -, read⟩ := lenArg_list (prog := prog) frame found list (init trivial)
      exact (evalCall_len (P := (· = .list es)) true k free builtin (lenOf_list es)
        fun j _ => Gives.exec ⟨_, rfl, read j⟩).weaken fun _ _ ⟨discarded, _, grown⟩ => ⟨discarded rfl, grown⟩
    | construct _ cons => simp [constructs_free free] at cons
    | print printFree builtin _ arity typedArgs scalar =>
      exact evalCall_print true k printFree builtin arity
        (fun a t hm => evalScalarTyped (typedArgs a t hm) (by
          rcases scalar t (List.of_mem_zip hm).2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)))
        scalar (calls.mono (Nat.le_of_lt lt)) frame
  have result : ∀ k < fuel, Executes (evalResult prog k env (.call f args) true) m
      (fun r store => Returns .noneType r ∧ Overwrites env m.store store) := by
    intro k lt
    cases k with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalResult]
      exact ((discarded k (by omega)).weaken fun r _ ⟨hNone, grown⟩ =>
        ⟨show Returns .noneType r from ⟨.none, hNone, .inl ⟨rfl, rfl⟩⟩, grown⟩).nested 1
  apply (execExprStmt (refs := false) result).weaken
  rintro _ store ⟨same, grown⟩
  rw [same]
  exact ScopePost.same (frame.overwrite grown) rfl (Confined.ofOverwrites grown)

/-- A statement evaluating an expression of the fragment keeps its scope
and the types of the values of its variables. -/
theorem RunsStmt.expr {prog : Program} {res : Ty} {vars : List VarState} {P : List (Name × Ty)} {e : Expr} {t : Ty}
    (typed : ScalarTyped prog vars e t) (expr : opExpr prog P e = true) :
    RunsStmt prog res vars vars true (.expr e) := by
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    exact .call typed (opExpr_free expr)
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  have evalEq (k : Nat) : evalResult prog k env e true = evalResult prog k env e := by
    cases k with
    | zero => rfl
    | succ k =>
      cases e with
      | call f args => exact (call ⟨f, args, rfl⟩).elim
      | _ => first | rfl | simp [opExpr] at expr
  have result : ∀ k < fuel, Executes (evalResult prog k env e true) m
      (fun r store => Returns t r ∧ Overwrites env m.store store) := by
    intro k lt
    rw [evalEq k]
    exact (frame.eval (calls.mono (Nat.le_of_lt lt)) typed (typed.valueTy (opExpr_notConstruct expr))).result
  apply (execExprStmt (refs := false) result).weaken
  rintro _ _ ⟨rfl, grown⟩
  exact ScopePost.same (frame.overwrite grown) rfl (Confined.ofOverwrites grown)

end MojoGrimoire.Soundness
