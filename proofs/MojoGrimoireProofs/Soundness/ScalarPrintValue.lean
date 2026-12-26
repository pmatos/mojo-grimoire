import MojoGrimoireProofs.Soundness.FilledNames
import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.ScalarPrintOrder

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

/-- The standard library's `print`, used as a value, writes its arguments'
line and gives `None`; its arguments are evaluated in order, and their calls
overwrite only scalars in cells of the caller's variables. -/
theorem evalCall_print {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {m : Machine}
    {args : List Expr} {types : List Ty} (discard : Bool) (fuel : Nat)
    (free : structFree prog "print" = true) (builtin : findCallee prog "print" = none)
    (bare : ∀ f rest, args ≠ .funRef f :: rest) (fills : tempsList args = []) (arity : types.length = args.length)
    (typed : ∀ a t, (a, t) ∈ args.zip types → ScalarRunsAt prog ctx vars env a t)
    (scalar : ∀ t ∈ types, t = .int ∨ t = .bool)
    (calls : ctx.ready fuel) (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (evalCall prog fuel env (.call "print" args) [] [] [] discard) m
      (fun r store => r = .value .none ∧ OverwritesAt ctx.fields env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    have temps : callTemps (.call "print" args) [] = ⟨[], []⟩ := rfl
    have lateNone (backs : Bool) : lateDrops backs [] = ([], []) := by cases backs <;> rfl
    have turns : calleeTurns "print" = ([], "print") := by simp [calleeTurns, print_ordinary.turns]
    rw [evalCall]
    simp only [temps, diesFirst_library print_ordinary free builtin, Bool.and_true, List.filter_nil, lateNone, callEnds, turns, print_ordinary.struct, findStruct_free print_ordinary free, builtin]
    apply Executes.nested 1
    have line : Executes (writingResult env "print" (evalOperand prog j env) (loadOperand prog j env) args
        (dropAll prog j env []) (Interp.finishCall (destroy prog j) (dropAll prog j env) [] [] discard ⟨[], []⟩ [] 0)
        (loadGetter prog j env)) m (fun r store => r = .value .none ∧ OverwritesAt ctx.fields env m.store store) := by
      unfold writingResult
      have noWrite : Check.writesText "print" = false := by decide +kernel
      have noText : ("print" == "String") = false := by decide
      rw [Ended.printLine_plain bare]
      simp only [endWritten_plain fills, noWrite, noText, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
      refine Executes.bind (RunsAs.executes (post := fun _ store => store = m.store)
        ((turnRuns m).weaken fun _ _ h => by rw [h])) ?_
      rintro _ m₀ same
      rw [← same] at frame ⊢
      refine (RunsAs.executes (post := fun vs store => OverwritesAt ctx.fields env m₀.store store ∧
        (∀ v ∈ vs, Ended.Writes v.value) ∧ destroyWritten (loadGetter prog j env) (writtenTemps vs) = pure ())
        ((writtenOrder (partsPrint (vars := vars) (ctx.mono calls (Nat.le_succ j)) args types m₀ arity frame
          fun a t h => ⟨typed a t h, scalar t (List.of_mem_zip h).2⟩) fun _ _ held => held.1).weaken
          fun _ _ ⟨_, held, all, _, dies⟩ => ⟨held.2, all, dies⟩)).bind ?_
      rintro vs s ⟨grown, all, dies⟩
      refine Executes.bind (RunsAs.executes (post := fun _ store => store = s.store.push Ended.lineLeft)
        ((lineRuns all _ s).weaken fun _ _ ⟨_, _, _, _, h, _⟩ => by rw [h])) ?_
      rintro _ s1 same
      rw [dies]
      refine (ReadOnly.pure () s1).bindExec ((dropEmptyRead prog j env s1).bindExec ?_)
      exact (finishNone prog j env discard s1).bind fun _ s2 e2 => Executes.pure ⟨rfl, by rw [e2, same]; exact grown.pushed _⟩
    refine line.bind fun r s ⟨eq, grown⟩ => ?_
    subst eq
    refine (dropEmptyRead prog j env s).bindExec (Executes.pure ⟨?_, grown⟩)
    cases discard <;> rfl

/-- The standard library's `print`, used as a value, is the value `None`, as
a value, an operand and a result. -/
theorem ScalarEvaluation.print {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {m : Machine}
    {args : List Expr} {types : List Ty} {fuel : Nat}
    (free : structFree prog "print" = true) (builtin : findCallee prog "print" = none)
    (bare : ∀ f rest, args ≠ .funRef f :: rest) (fills : tempsList args = []) (arity : types.length = args.length)
    (typed : ∀ a t, (a, t) ∈ args.zip types → ScalarRunsAt prog ctx vars env a t)
    (scalar : ∀ t ∈ types, t = .int ∨ t = .bool)
    (calls : ctx.ready fuel) (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    ScalarEvaluationAt ctx.fields prog fuel env m (.call "print" args) .noneType :=
  ScalarEvaluation.ofCall free fun n lt =>
    (evalCall_print false (n + 1) free builtin bare fills arity typed scalar (ctx.mono calls (Nat.le_of_lt lt)) frame).weaken
      fun _ _ h => by
        obtain ⟨rfl, more⟩ := h
        exact ⟨⟨Value.none, rfl, Or.inl ⟨rfl, rfl⟩⟩, more⟩

end MojoGrimoire.Soundness
