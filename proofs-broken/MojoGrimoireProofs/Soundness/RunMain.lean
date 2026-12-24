import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoire.Soundness.Statement

/-!
Calling a function binds its parameters, runs its body, cleans up the
locals the body leaves and then runs what dies once the call returns. A
run calls `main` with no arguments, whatever other functions the program
declares. Each step is safe when the one before it leaves a state that
the next accepts. A `return` leaves the body with its value, skipping the
cleanup at the end of the body.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A program whose `main` takes no parameters, and whose body is safe from
no variables and an empty store at every fuel, runs to an allowed outcome
at every fuel and every call-stack depth, whatever other functions it
declares. -/
theorem runMain_of_body {prog : Program} {fd : FunDecl}
    (found : findFun prog "main" = some fd) (params : fd.params = [])
    {returned : Result → Array Value → Prop}
    (body : ∀ n (m : Machine), m.store = #[] →
      Executes (runBody prog n fd.origin.isSome [] fd.body) m returned)
    (fuel depth : Nat) : Allowed (runMain prog fuel depth) := by
  have named : fd.name = "main" := by
    simp only [findFun, show "main".startsWith "#" = false by decide +kernel, Bool.not_false, ite_true, Option.orElse_eq_orElse,
      Option.orElse_eq_or, Option.or_none] at found
    simpa using List.find?_some found
  have calls : ∀ m : Machine, m.store = #[] → Executes (callFun prog fuel fd []) m (fun _ _ => True) := by
    intro m empty
    apply callFun_of_body (bound := fun env store => env = [] ∧ store = #[])
      (narrow := fun _ _ _ => trivial) fuel (by rw [named]; decide +kernel) (by
      rw [params]; rfl)
    · rw [params]
      exact Executes.pure ⟨rfl, empty⟩
    · rintro n _ s - ⟨rfl, empty⟩
      exact body n s empty
    · intro _ _ _ _ _
      exact Executes.pure True.intro
  simp only [runMain, runMainIn, Program.indexed_eq, found]
  have safe := (calls ⟨#[], #[], depth, Thunk.mk fun _ => trivialStructs prog.structs, none, [], some {},
    .ofStructs prog.structs prog.decorators⟩ rfl).run rfl rfl
  generalize (callFun prog fuel fd []).run _ = result at *
  obtain ⟨signal, m⟩ := result
  cases signal with
  | ok => trivial
  | error sig => cases sig with
    | returned => exact safe.1.2.elim
    | exited _ | raised _ => exact safe.1.elim
    | outside _ => trivial
    | error err => cases err <;> first | trivial | exact safe.1.elim

end MojoGrimoire.Soundness
