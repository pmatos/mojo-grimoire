import MojoGrimoireProofs.Soundness.CallFrame
import MojoGrimoireProofs.Soundness.ValuePart

/-!
Destroying places of the store: whole cells, and fields of a cell, as the
destructor of a struct destroys the fields of `self` one by one. A place is
due when it holds a value that can be destroyed safely, or holds nothing
and its destruction is conditional. Destroying a due place leaves nothing
in it and changes no part of the store apart from it. The same holds of
each way in which several places are destroyed in order: by an operation
(`dropAll`), by the drop statements at the start of a block, and by a
function that returns (`destroyOwned`). Reading a place that holds nothing,
or destroying it unconditionally once there is fuel to do so, is stuck.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- One inserted drop statement destroys its place, and keeps the variables
in scope. -/
theorem dropStmtDue {prog : Program} {fuel : Nat} {refs : Bool} {env : Env} {m : Machine} {s : Stmt}
    {p : Place} {ifPresent : Bool} {r : Ref} (stmt : dropOf s = some (p, ifPresent))
    (located : ∀ n (s : Machine), ReadOnly (placeRef prog n env p) s r)
    (due : ∀ n < fuel, Due (destroy prog n) m.store r ifPresent) :
    Executes (execStmt prog fuel refs env s) m (fun env' store => env' = env ∧ Cleared [r] m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    cases s <;> simp only [dropOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at stmt
    case drop q =>
      obtain ⟨rfl, rfl⟩ := stmt
      rw [execStmt]
      refine Executes.nested 1 (Executes.bind ?_ fun _ _ h => Executes.pure ⟨rfl, h⟩)
      exact dropAllDue (ref := fun _ => r) (by simpa using located) (by simp)
        fun k eq => by simpa using due k (by omega)
    case dropIfPresent q =>
      obtain ⟨rfl, rfl⟩ := stmt
      rw [execStmt]
      refine Executes.nested 1 ?_
      exact (located n m).bindExec ((destroyDue (due n (Nat.lt_succ_self n))).bind fun _ _ h =>
        Executes.pure ⟨rfl, h⟩)

/-- A block that starts with inserted drops of places that share no part,
each due, destroys them in order, and then runs the rest of the block from
the store they leave. -/
theorem dropsThen {α : Type} {prog : Program} {refs : Bool} {env : Env} {rest : List Stmt} {stmt : α → Stmt}
    {ref : α → Ref} {post : Env → Array Value → Prop} {ret : Result → Array Value → Prop} (xs : List α) :
    ∀ (fuel : Nat) (m : Machine),
      (∀ x ∈ xs, ∃ p ifPresent, dropOf (stmt x) = some (p, ifPresent) ∧
        (∀ n (s : Machine), ReadOnly (placeRef prog n env p) s (ref x)) ∧
        ∀ n < fuel, Due (destroy prog n) m.store (ref x) ifPresent) →
      (xs.Pairwise fun a b => RefApart (ref a) (ref b)) →
      (∀ n ≤ fuel, ∀ s : Machine, Cleared (xs.map ref) m.store s.store →
        Executes (execBlock prog n refs env rest) s post ret) →
      Executes (execBlock prog fuel refs env (xs.map stmt ++ rest)) m post ret := by
  induction xs with
  | nil => exact fun fuel m _ _ next => next fuel (Nat.le_refl _) m (Cleared.nil _)
  | cons x xs ih =>
    intro fuel m due apart next
    cases fuel with
    | zero => rw [execBlock]; exact Executes.out _ _
    | succ n =>
      rw [List.pairwise_cons] at apart
      rw [List.map_cons, List.cons_append, execBlock]
      obtain ⟨p, ifPresent, drop, located, ready⟩ := due x (.head _)
      refine (dropStmtDue drop located fun k lt => ready k (by omega)).noReturn.bind ?_
      rintro env' s ⟨rfl, first⟩
      refine ih n s (fun y mem => ?_) apart.2 fun k le t rest => next k (by omega) t ?_
      · obtain ⟨q, g, drop, located, ready⟩ := due y (.tail _ mem)
        exact ⟨q, g, drop, located, fun k lt =>
          (ready k (by omega)).spared first.spares (by simpa using apart.1 y mem)⟩
      · exact first.cons rest apart.1

end MojoGrimoire.Soundness
