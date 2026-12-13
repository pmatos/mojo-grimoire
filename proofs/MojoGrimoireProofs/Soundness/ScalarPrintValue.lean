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
  intro depth
  exact ⟨rfl, rfl⟩

/-- The standard library's `print`, used as a value, writes its arguments'
line and gives `None`; its arguments are evaluated in order, and their calls
overwrite only scalars in cells of the caller's variables. -/
theorem evalCall_print {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {m : Machine}
    {args : List Expr} {types : List Ty} (discard : Bool) (fuel : Nat)
    (free : structFree prog "print" = true) (builtin : findCallee prog "print" = none)
    (arity : types.length = args.length)
    (typed : ∀ a t, (a, t) ∈ args.zip types → ScalarRunsAt prog ctx vars env a t)
    (scalar : ∀ t ∈ types, t = .int ∨ t = .bool)
    (calls : ctx.ready fuel) (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (evalCall prog fuel env (.call "print" args) [] [] [] discard) m
      (fun r store => r = .value .none ∧ OverwritesAt ctx.fields env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    rw [evalCall]
    simp only [findStruct_free free, builtin, List.isEmpty_nil, ite_true, List.filter_nil]
    unfold printResult
    apply Executes.nested 1
    unfold printLine
    simp only [bind_assoc]
    apply Executes.bind (RunsAs.executes
      (post := fun os store => (∀ part ∈ os, PartLoads store part) ∧ OverwritesAt ctx.fields env m.store store)
      (partsPrint (vars := vars) (ctx.mono calls (Nat.le_succ j)) args types m arity frame
        (fun a t h => ⟨typed a t h, scalar t (List.of_mem_zip h).2⟩)))
    rintro os s0 ⟨loaded, grown⟩
    apply Executes.bind ((loadFirst_read _ _ (partText s0.store) os s0
      (fun part mem => by
        match part, loaded part mem with
        | Sum.inl _, _ => exact ReadOnly.pure _ s0
        | Sum.inr _, ⟨t, oa⟩ => exact (oa.loadExact prog j env).bind (ReadOnly.pure _ s0))
      (fun part mem => by
        match part, loaded part mem with
        | Sum.inl _, _ => simp
        | Sum.inr _, ⟨_, oa⟩ => simp [oa.rank])).executes)
    rintro parts s1 ⟨hp, same⟩
    apply Executes.bind (RunsAs.executes (post := fun _ store => store = s1.store)
      (emitRuns (" ".intercalate parts) s1))
    rintro _ s2 same2
    apply (dropEmptyRead prog j env s2).bindExec
    simp only [pure_bind, dropMade, Bool.and_true]
    apply (dropEmptyRead prog j env s2).bindExec
    cases discard
    · simp only [Bool.false_eq_true, ite_false]
      apply (dropEmptyRead prog j env s2).bindExec
      exact Executes.pure ⟨rfl, by rw [same2, same]; exact grown⟩
    · simp only [ite_true, bind_assoc]
      apply (destroy_none prog j s2).bind
      intro _ s3 e3
      apply (dropEmptyRead prog j env s3).bindExec
      exact Executes.pure ⟨rfl, by rw [e3, same2, same]; exact grown⟩

/-- The standard library's `print`, used as a value, is the value `None`, as
a value, an operand and a result. -/
theorem ScalarEvaluation.print {prog : Program} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {m : Machine}
    {args : List Expr} {types : List Ty} {fuel : Nat}
    (free : structFree prog "print" = true) (builtin : findCallee prog "print" = none)
    (arity : types.length = args.length)
    (typed : ∀ a t, (a, t) ∈ args.zip types → ScalarRunsAt prog ctx vars env a t)
    (scalar : ∀ t ∈ types, t = .int ∨ t = .bool)
    (calls : ctx.ready fuel) (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    ScalarEvaluationAt ctx.fields prog fuel env m (.call "print" args) .noneType :=
  ScalarEvaluation.ofCall free fun n lt =>
    (evalCall_print false (n + 1) free builtin arity typed scalar (ctx.mono calls (Nat.le_of_lt lt)) frame).weaken
      fun _ _ h => by
        obtain ⟨rfl, more⟩ := h
        exact ⟨⟨Value.none, rfl, Or.inl ⟨rfl, rfl⟩⟩, more⟩

end MojoGrimoire.Soundness
