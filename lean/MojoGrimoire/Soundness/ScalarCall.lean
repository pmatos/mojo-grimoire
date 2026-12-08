import MojoGrimoire.Soundness.ListLen
import MojoGrimoire.Soundness.ScalarPrintValue
import MojoGrimoire.Soundness.ScalarScope

/-!
A statement that calls a function with scalar arguments, or the standard
library's `len` of an `Int` or a list variable, and destroys the value it gives back, `None`
or a scalar. When every function is safe to call with less fuel, the call
keeps every cell of the caller but those of variables passed `mut`, which
hold scalars of the same types, so the caller's frame holds after it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program}

/-- A call statement keeps the variables and overwrites only scalars in
cells of the caller's variables, with scalars of the same types, when the
call, discarded, at every fuel below the statement's, gives nothing and
does the same. -/
theorem execCall {prog : Program} {f refs env m fuel} {args : List Expr}
    (discarded : ∀ k < fuel, Executes (evalCall prog k env (.call f args) [] [] [] true) m
      (fun r store => r = .value .none ∧ Overwrites env m.store store)) :
    Executes (execStmt prog fuel refs env (.expr (.call f args))) m
      (fun env' store => env' = env ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [execStmt]
    apply Executes.nested 1
    cases n with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalResult]
      apply Executes.bind (Executes.nested 1 (discarded k (by omega)))
      rintro _ s0 ⟨rfl, e0⟩
      apply (Executes.pure (a := Value.none) (m := s0)
        (post := fun v s => v = .none ∧ s = s0.store) ⟨rfl, rfl⟩).bind
      rintro _ s1 ⟨rfl, e1⟩
      apply (destroy_none prog (k + 1) s1).bind
      intro _ s2 e2
      exact Executes.pure ⟨rfl, e2 ▸ e1 ▸ e0⟩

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
  apply (execCall (refs := false) discarded).weaken
  rintro _ store ⟨same, grown⟩
  rw [same]
  exact ScopePost.same (frame.overwrite grown) rfl (Confined.ofOverwrites grown)

end MojoGrimoire.Soundness
