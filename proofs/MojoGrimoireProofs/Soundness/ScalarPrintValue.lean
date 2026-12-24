import MojoGrimoireProofs.Soundness.ScalarCallValue

/-!
Evaluating `print` used as a value, in a program of the fragment: it writes
the line of its arguments and gives `None`, its arguments evaluated in order,
and their calls overwrite only scalars in cells of the caller's variables.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An evaluated argument of `print` that loads keeps loading in a store
that overwrites its own. -/
theorem partLoads_overwrite {fields : List Ref} {env : Env} {store store' : Array Value} {part : Sum String Operand}
    (h : PartLoads store part) (more : OverwritesAt fields env store store') : PartLoads store' part := by
  match part, h with
  | .inl _, _ => trivial
  | .inr _, ⟨t, typed⟩ => exact ⟨t, typed.overwrite more⟩

/-- Evaluating the arguments of `print` in order gives operands that load
in the store the last one leaves, and overwrites only scalars in cells of
the variables: an argument may call a function. -/
theorem partsPrint {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {fuel : Nat}
    (calls : ctx.ready fuel) :
    ∀ (args : List Expr) (types : List Ty) (m : Machine), types.length = args.length →
      ScalarFrameAt ctx.parts prog m.store vars env building →
      (∀ a t, (a, t) ∈ args.zip types → ScalarRunsAt prog ctx vars env a t ∧ (t = .int ∨ t = .bool)) →
      RunsAs (args.mapM fun
        | .str t => pure (Sum.inl t)
        | a => do pure (Sum.inr (← evalOperand prog fuel env a))) m
        (fun os s => (∀ part ∈ os, PartLoads s.store part) ∧ OverwritesAt ctx.fields env m.store s.store)
  | [], _, _, _, _, _ => partsDone ⟨by simp, OverwritesAt.refl _ _⟩
  | a :: rest, [], _, hlen, _, _ => by simp at hlen
  | a :: rest, t :: ts, m, hlen, frame, typed => by
    obtain ⟨run, scalar⟩ := typed a t (by simp)
    have first : RunsAs (match a with
        | .str text => pure (Sum.inl text)
        | a => do pure (Sum.inr (← evalOperand prog fuel env a))) m
        (fun part s => PartLoads s.store part ∧ OverwritesAt ctx.fields env m.store s.store) := by
      cases a with
      | str text => exact RunsAs.pure ⟨trivial, OverwritesAt.refl _ _⟩
      | _ =>
        exact (run fuel m calls frame).operand.runs.bind fun _ s ⟨oa, more⟩ =>
          RunsAs.pure (post := fun part s => PartLoads s.store part ∧ OverwritesAt ctx.fields env m.store s.store)
            ⟨⟨t, oa⟩, more⟩
    rw [List.mapM_cons]
    apply RunsAs.bind first
    rintro part s ⟨loads, grown⟩
    refine (partsPrint (vars := vars) calls rest ts s (by simpa using hlen)
      (frame.overwrite grown (.inr (ctx.accepted calls))) (fun b u h => typed b u (by simp at h ⊢; exact Or.inr h))).bind
      ?_
    intro xs s' hs'
    exact RunsAs.pure ⟨fun y mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact partLoads_overwrite loads hs'.2
      · exact hs'.1 y mem, grown.trans hs'.2⟩

/-- Writing a line of `print` changes no cell of the store. -/
theorem emitRuns (line : String) (m : Machine) :
    RunsAs (emit line) m (fun _ s => s.store = m.store) := by
  intro depth writable
  exact ⟨⟨rfl, writable⟩, rfl⟩

end MojoGrimoire.Soundness
