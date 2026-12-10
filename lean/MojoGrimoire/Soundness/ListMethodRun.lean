import MojoGrimoire.Soundness.ListMethodFrame
import MojoGrimoire.Soundness.ScalarCall

/-! List mutation evaluates to its scalar result or `None` and
preserves the calling frame, even when the result is discarded. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A checked list receiver is a live list local, initialized when the
checker enforces initialization. -/
def ListReceiver (strict : Prop) (vars : List VarState) (x : Name) (u : Ty) : Prop :=
  ∃ v, vars.find? (·.name == x) = some v ∧ ScalarAccess v.access ∧ v.ty = .list u ∧
    (u = .int ∨ u = .bool) ∧ (strict → initialized v.uninit [] = true)

/-- At the root of a statement or initializer, a list change operates on
one local while its operands use the scalar expression grammar. -/
inductive ListMutation (prog : Program) (strict : Prop) (vars : List VarState) : Expr → Ty → Prop where
  | append {x e u} : ListReceiver strict vars x u → ScalarTypedAs prog strict vars e u →
      ListMutation prog strict vars (.method (.var x) "append" [e]) .noneType
  | popLast {x u} : ListReceiver strict vars x u →
      ListMutation prog strict vars (.method (.var x) "pop" []) u
  | popIndex {x i u} : ListReceiver strict vars x u → ScalarTypedAs prog strict vars i .int →
      ListMutation prog strict vars (.method (.var x) "pop" [i]) u

/-- A change to a list can rewrite that list and replace scalar cells, but
still preserves the entire local frame. -/
theorem ListMutation.eval {prog : Program} {strict : Prop} {vars : List VarState} {env m e t fuel}
    (typed : ListMutation prog strict vars e t) (live : strict)
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel) (discard : Bool) :
    Executes (evalResult prog fuel env e discard) m
      (fun r store => Returns (if discard then .noneType else t) r ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have below := calls.mono (Nat.le_succ n)
    cases typed with
    | append receiver value =>
      obtain ⟨_, found, access, list, scalar, init⟩ := receiver
      have append := evalAppendFrame frame below found access list scalar (init live) (value.strict live) discard
      change Executes (nested 1 (evalCall _ _ _ _ [] [] [] _)) _ _
      simpa only [ite_self] using (append.nested 1)
    | popLast receiver =>
      obtain ⟨_, found, access, list, scalar, init⟩ := receiver
      exact (evalPopLastFrame (fuel := n) frame found access list scalar (init live) discard).nested 1
    | popIndex receiver index =>
      obtain ⟨_, found, access, list, scalar, init⟩ := receiver
      exact (evalPopIndexFrame frame below found access list scalar (init live) (index.strict live) discard).nested 1

/-- Reading the result of a list change preserves its frame and gives
a value of the checked result type. -/
theorem ListMutation.value {prog : Program} {strict : Prop} {vars : List VarState} {env m e t fuel}
    (typed : ListMutation prog strict vars e t) (live : strict)
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel) :
    Executes (evalExpr prog fuel env e) m
      (fun w store => ValueOf t w ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have eval := typed.eval live frame (calls.mono (Nat.le_succ n)) false
    have result : Executes (do (← evalResult prog n env e false).read) m
        (fun w store => ValueOf t w ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
      apply eval.bind
      rintro r store ⟨⟨w, rfl, value⟩, after, localEffect⟩
      exact Executes.pure ⟨value, after, localEffect⟩
    cases typed <;> exact result.nested 1

/-- Discarding a list change destroys only its scalar result. -/
theorem ListMutation.exec {prog : Program} {strict : Prop} {vars : List VarState} {env m e t fuel refs}
    (typed : ListMutation prog strict vars e t) (live : strict)
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.expr e)) m
      (fun env' store => env' = env ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  have method : ∃ x name args, e = .method (.var x) name args := by
    cases typed <;> exact ⟨_, _, _, rfl⟩
  obtain ⟨x, name, args, rfl⟩ := method
  exact execExprStmt (t := .noneType) (fun _ h => by cases h) (fun _ h => by cases h)
    fun n hn => typed.eval live frame (calls.mono (Nat.le_of_lt hn)) true

/-- A statement that changes a list local keeps the caller's scope and
has the usual frame preservation and confinement. -/
theorem RunsStmt.listMutation {prog : Program} {res : Ty} {vars : List Check.VarState}
    {strict : Prop} {e : Expr} {t : Ty} (typed : ListMutation prog strict vars e t) (live : strict) :
    RunsStmt prog res vars vars true (.expr e) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (typed.exec (refs := false) live frame calls).weaken
  rintro env' _ ⟨rfl, after, localEffect⟩
  exact ScopePost.same after rfl localEffect

end MojoGrimoire.Soundness
