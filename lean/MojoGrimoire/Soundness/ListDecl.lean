import MojoGrimoire.Soundness.ListLiteral
import MojoGrimoire.Soundness.ScalarScope

/-!
The declaration of a list local, `var xs: List[u] = [e₁, …, eₙ]` or
`List[u]()`, with `u` an `Int` or a `Bool`. The literal runs first and may
overwrite the store by calling functions; the new cell, past every cell it
leaves, holds the list.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A list declaration evaluates its literal and puts the list in a new
cell, which extends the frame. -/
theorem execListDecl {prog : Program} {env vars m x u es fuel}
    (frame : ScalarFrame m.store vars env) (fresh : ∀ v ∈ vars, v.name ≠ x)
    (elem : u = .int ∨ u = .bool) (typed : ∀ e ∈ es, ScalarTyped prog vars e u) (refs : Bool)
    (calls : SafeCalls prog fuel) :
    Executes (execStmt prog fuel refs env (.decl x (.list u) (some (.list (.list u) es)))) m
      (fun env' store => (∃ loc, env' = (x, scalarBinding loc (.list u)) :: env) ∧
        ScalarFrame store (scalarLocal x (.list u) true :: vars) env' ∧ Confined env env' m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    apply Executes.nested 1
    apply (evalListLiteral frame elem typed (calls.mono (Nat.le_succ n))).bind
    rintro w s ⟨value, grown⟩
    exact (declareSlot (frame.overwrite grown) fresh (ScalarCell.initial value)).weaken
      fun _ _ ⟨eq, next, confined⟩ => ⟨⟨_, eq⟩, next, (Confined.ofOverwrites grown).trans confined⟩

/-- Declaring a list local extends the block's local scope by one fresh
binding. -/
theorem RunsStmt.declareList {prog res vars x u es} (fresh : ∀ v ∈ vars, v.name ≠ x)
    (elem : u = .int ∨ u = .bool) (typed : ∀ e ∈ es, ScalarTyped prog vars e u) :
    RunsStmt prog res vars (scalarLocal x (.list u) true :: vars) true
      (.decl x (.list u) (some (.list (.list u) es))) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (execListDecl frame fresh elem typed false calls).weaken
  rintro _ store ⟨⟨_, rfl⟩, next, confined⟩
  exact ScopePost.decl next confined

end MojoGrimoire.Soundness
