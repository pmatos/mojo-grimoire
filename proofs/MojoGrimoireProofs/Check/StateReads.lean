import MojoGrimoireProofs.Check.PointerReads

/-!
The probes of the checker that only read its state: the variable a name
finds, the type and the shapes of a place, and whether a place may be
read. None of them changes the state, whether it succeeds or its failure is
handled. Proofs about an accepted program pass over them with these lemmas.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a read of the place `p` asks last: a value in a case of an `enum` needs one that is not aligned. -/
def requireRoom (prog : Program) (p : Place) : CheckM Unit := do
  if let .field q "$case" := p then requireNoRoom prog (← placeTy prog q)

/-- Reading a place types it, then requires it readable. -/
theorem readPlace_eq (prog : Program) (p : Place) :
    readPlace prog p = (do
      let t ← placeTy prog p
      requireReadable prog p
      requireRoom prog p
      pure t) := by
  unfold readPlace requireRoom
  split <;> simp only [bind_assoc, pure_bind]

end MojoGrimoire.Check

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core

/-- Finding a variable reads the state. -/
theorem readonly_lookup (x : Name) : ReadOnly (lookup x) := by
  unfold lookup findVar
  rw [bind_assoc]
  refine Preserves.get.bind fun s => ?_
  rw [pure_bind]
  split <;> first | exact Preserves.pure _ | exact Preserves.throw _

/-- Requiring that a type copies implicitly reads the state. -/
theorem readonly_implicit (p : Program) (t : Ty) : ReadOnly (requireImplicitCopy p t) := by
  unfold requireImplicitCopy
  apply Preserves.get.bind
  intro s
  repeat' first | exact Preserves.pure _ | exact Preserves.throw _ | split | (refine Preserves.bind ?_ fun _ => ?_)

/-- A handled action reads the state when it and its handler do. -/
theorem readonly_try {α} {act : CheckM α} {handler : CheckError → CheckM α}
    (body : ReadOnly act) (caught : ∀ e, ReadOnly (handler e)) : ReadOnly (tryCatch act handler) := by
  intro s out a run
  change Except.tryCatch (act.run s) (fun e => (handler e).run s) = _ at run
  cases h : act.run s with
  | ok pair =>
    rw [h] at run
    cases run
    exact body s _ _ h
  | error e =>
    rw [h] at run
    exact caught e s out a run

/-- An action that reads the state does so over a list. -/
theorem readonly_mapM {α β} (f : α → CheckM β) (each : ∀ a, ReadOnly (f a)) :
    ∀ xs : List α, ReadOnly (xs.mapM f)
  | [] => Preserves.pure _
  | a :: as => by
    rw [List.mapM_cons]
    exact (each a).bind fun _ => (readonly_mapM f each as).bind fun _ => Preserves.pure _

/-- Typing a place reads the state. -/
theorem type_readonly (p : Program) (q : Place) : ReadOnly (placeTy p q) := by
  match q with
  | .var x | .deref x _ => exact (readonly_lookup _).bind fun _ => Preserves.pure _
  | .field q f =>
    have lacked : ReadOnly (rejectLackedMember p q f) := by
      intro s out v run
      rw [rejectLackedMember_run] at run
      split at run
      · split at run <;> cases run
        rfl
      · cases run
        rfl
    exact lacked.bind fun _ => (type_readonly p q).bind fun _ => Preserves.lift _
  | .index q _ => exact (type_readonly p q).bind fun _ => Preserves.lift _
  | .transferred q => exact type_readonly p q

/-- Deciding whether a place is the element of an `Int` reads the state,
and gives an answer. -/
theorem intElem_readonly (p : Program) (q : Place) (s : State) :
    ∃ b, (intElem p q).run s = .ok (b, s) := by
  cases q with
  | index b _ =>
    unfold intElem
    cases h : (placeTy p b).run s with
    | error e =>
      refine ⟨none, ?_⟩
      show Except.tryCatch ((placeTy p b >>= fun t => pure (some (computedElement t))).run s) _ = _
      rw [StateT.run_bind, h]
      rfl
    | ok pair =>
      obtain ⟨t, mid⟩ := pair
      have same : mid = s := type_readonly p b s mid t h
      refine ⟨some (computedElement t), ?_⟩
      show Except.tryCatch ((placeTy p b >>= fun t => pure (some (computedElement t))).run s) _ = _
      rw [StateT.run_bind, h, same]
      rfl
  | var _ | deref _ _ | field _ _ | transferred _ => exact ⟨some false, rfl⟩

/-- Deciding whether a place is the element of an `Int`, as a boolean,
reads the state, and gives an answer. -/
theorem intElemBool_readonly (p : Program) (q : Place) (s : State) :
    ∃ b, (intElemBool p q).run s = .ok (b, s) := by
  obtain ⟨o, h⟩ := intElem_readonly p q s
  refine ⟨o == some true, ?_⟩
  unfold intElemBool
  rw [StateT.run_bind, h]
  rfl

/-- Whether a place is reached through a reference reads the state. -/
theorem throughTemp_readonly (q : Place) : ReadOnly (throughTemp q) := by
  unfold throughTemp
  exact Preserves.get.bind fun _ => Preserves.pure _

/-- Deciding whether a place is the element of an `Int`, as a boolean,
reads the state. -/
theorem intElemBool_preserves (p : Program) (q : Place) : ReadOnly (intElemBool p q) := by
  intro s out b h
  obtain ⟨b', h'⟩ := intElemBool_readonly p q s
  rw [h'] at h
  cases h
  rfl

/-- The shape of a place is read from the state. -/
theorem shape_readonly (p : Program) (q : Place) : ReadOnly (shapeOf p q) := by
  match q with
  | .var _ | .deref _ _ => exact Preserves.pure _
  | .field q _ => exact (shape_readonly p q).bind fun _ => Preserves.pure _
  | .index q _ =>
    exact (shape_readonly p q).bind fun _ =>
      (readonly_try ((type_readonly p q).bind fun _ => Preserves.pure _) fun _ => Preserves.pure _).bind
        fun _ => Preserves.pure _
  | .transferred q => exact shape_readonly p q

/-- The type of an operand that is a place is read from the state. -/
theorem operandTy_place_readonly (p : Program) (q : Place) : ReadOnly (operandTy p (.place q)) := by
  unfold operandTy
  simp only [operandTy.formTy]
  exact readonly_try ((type_readonly p q).bind fun _ => Preserves.pure _) (fun _ => Preserves.pure _)

/-- An error of the flow phase leaves the state. -/
theorem flowThrow_readonly (err : CheckError) : ReadOnly (flowThrow err) := by
  unfold flowThrow flowThrowAt flowCheckAt
  apply Preserves.get.bind
  intro s
  split <;> first | apply Preserves.pure | apply Preserves.throw

end MojoGrimoire.Check.CallInput

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core CallInput

/-- An error of a stage of the flow phase leaves the state. -/
theorem throw_readonly (k : Stage) (err : CheckError) : ReadOnly (flowThrowAt k err) := by
  unfold flowThrowAt flowCheckAt
  apply Preserves.get.bind
  intro s
  split <;> first | apply Preserves.pure | apply Preserves.throw

/-- Requiring a place initialized reads the state. -/
theorem init_readonly (v : VarState) (q : Place) : ReadOnly (requireInit v q) := by
  unfold requireInit
  dsimp only
  split
  · exact Preserves.pure _
  · exact throw_readonly _ _

/-- Finding the part of a place that has a type changes nothing. -/
theorem typedPrefix_readonly (p : Program) (q : Place) : ReadOnly (typedPrefix p q) := by
  rw [typedPrefix.eq_def]
  refine readonly_try ((type_readonly p q).bind fun _ => Preserves.pure _) fun _ => ?_
  split
  · exact typedPrefix_readonly p _
  · exact typedPrefix_readonly p _
  · exact typedPrefix_readonly p _
  · exact Preserves.pure _
  · exact Preserves.pure _
termination_by q

/-- Requiring that a place may be read changes nothing. -/
theorem readable_readonly (p : Program) (q : Place) : ReadOnly (requireReadable p q) := by
  unfold requireReadable
  apply (readonly_lookup _).bind; intro v
  split
  · apply (init_readonly _ _).bind; intro _
    apply Preserves.bind _ (fun _ => Preserves.pure _)
    apply Preserves.loop; intro o _ _
    exact (readonly_lookup _).bind fun w => (init_readonly w o).bind fun _ => Preserves.pure _
  · have loop (os : List Place) : ReadOnly (forIn os PUnit.unit fun o (_ : PUnit) => do
        let o ← typedPrefix p o
        let target ← lookup (splitPlace o).1
        requireInit target o
        if let .iteratorArray sources := target.access then
          for source in sources do requireInit (← lookup (splitPlace source).1) source
        pure (ForInStep.yield PUnit.unit) : CheckM PUnit) := by
      apply Preserves.loop; intro o _ _
      apply (typedPrefix_readonly p o).bind; intro o
      apply (readonly_lookup _).bind; intro w
      apply (init_readonly w o).bind; intro _
      split
      · refine Preserves.bind ?_ fun _ => Preserves.pure _
        apply Preserves.loop; intro o _ _
        exact (readonly_lookup _).bind fun w => (init_readonly w o).bind fun _ => Preserves.pure _
      · exact Preserves.pure _
    have rest (b : Bool) : ReadOnly (if b = true then do
        flowThrow (CheckError.invalidatedReference q)
        let _ ← (forIn (List.map (fun x => rebase x q) ‹List Place›) PUnit.unit fun o (_ : PUnit) => do
          let o ← typedPrefix p o
          let target ← lookup (splitPlace o).1
          requireInit target o
          if let .iteratorArray sources := target.access then
            for source in sources do requireInit (← lookup (splitPlace source).1) source
          pure (ForInStep.yield PUnit.unit) : CheckM PUnit)
        pure ()
      else do
        let _ ← (forIn (List.map (fun x => rebase x q) ‹List Place›) PUnit.unit fun o (_ : PUnit) => do
          let o ← typedPrefix p o
          let target ← lookup (splitPlace o).1
          requireInit target o
          if let .iteratorArray sources := target.access then
            for source in sources do requireInit (← lookup (splitPlace source).1) source
          pure (ForInStep.yield PUnit.unit) : CheckM PUnit)
        pure ()) := by
      cases b
      · exact (loop _).bind fun _ => Preserves.pure _
      · exact (throw_readonly _ _).bind fun _ => (loop _).bind fun _ => Preserves.pure _
    dsimp only
    split
    · exact (init_readonly _ _).bind fun _ => Preserves.get.bind fun st => rest (st.stale.contains v.name)
    · exact Preserves.get.bind fun st => rest (st.stale.contains v.name)
  · exact (init_readonly _ _).bind fun _ => requirePointers_readonly _ _ _

/-- What a read asks of a case of an `enum` changes nothing. -/
theorem room_readonly (p : Program) (q : Place) : ReadOnly (requireRoom p q) := by
  unfold requireRoom
  split
  · refine (type_readonly p _).bind fun t => ?_
    unfold requireNoRoom instThrow instCheck
    split
    · split
      · exact Preserves.get.bind fun _ => by split <;> first | exact Preserves.throw _ | exact Preserves.pure _
      · exact Preserves.pure _
    · exact Preserves.pure _
  · exact Preserves.pure _

/-- Reading a place reads the state. -/
theorem read_readonly (p : Program) (q : Place) : ReadOnly (readPlace p q) := by
  rw [readPlace_eq]
  exact (type_readonly p q).bind fun _ => (readable_readonly p q).bind fun _ => (room_readonly p q).bind fun _ => Preserves.pure _

/-- A failing action under a handler runs the handler from the state
before the action. -/
theorem try_fails {α : Type} (x : CheckM α) (h : CheckError → CheckM α) (s : State) (e : CheckError)
    (fails : x.run s = .error e) : (tryCatch x h).run s = (h e).run s := by
  show tryCatch (x.run s) (fun e => (h e).run s) = _
  rw [fails]; rfl

/-- A handled action that succeeds gives what it gives unhandled. -/
theorem catch_ok {α : Type} {x : CheckM α} {h : CheckError → CheckM α} {s : State} {v : α × State}
    (ok : x.run s = .ok v) : (tryCatch x h).run s = .ok v := by
  show tryCatch (x.run s) (fun e => (h e).run s) = _
  rw [ok]; rfl

/-- An action whose handler always throws succeeds only by itself. -/
theorem catch_throws {α : Type} {x : CheckM α} {h : CheckError → CheckM α} (throws : ∀ e, ∃ e', h e = throw e')
    {s : State} {v : α × State} (ok : (tryCatch x h).run s = .ok v) : x.run s = .ok v := by
  cases run : x.run s with
  | ok w => rw [catch_ok run] at ok; exact ok
  | error e =>
    obtain ⟨e', eq⟩ := throws e
    rw [try_fails x h s e run, eq] at ok
    cases ok

end MojoGrimoire.Check.TypeCleanup

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup

/-- The shapes of a place are read from the state. -/
theorem placeShapes_readonly (prog : Program) (p : Place) : ReadOnly (placeShapes prog p) := by
  unfold placeShapes
  apply (shape_readonly prog p).bind; intro ⟨_, steps⟩
  apply Preserves.get.bind; intro s
  dsimp only
  split <;> exact Preserves.pure _

/-- Whether a later change invalidates a place only reads the state. -/
theorem requireUnchanged_readonly (prog : Program) (p : Place) (k : Nat) : ReadOnly (requireUnchanged prog p k) := by
  unfold requireUnchanged
  apply Preserves.get.bind
  intro s
  dsimp only
  split
  · exact Preserves.pure _
  · refine (placeShapes_readonly prog p).bind fun _ => ?_
    split
    · exact flowThrow_readonly _
    · exact Preserves.pure _

/-- An argument that is read and then accepted for a type without pointers is
read as its place is. -/
theorem readPassed_ok {α : Type} {prog : Program} {callee : Name} {p : Place} {next : Ty → CheckM α} {s : State}
    {r : α × State} (fails : ∀ t s r, holdsPointer t = true → (next t).run s ≠ .ok r)
    (ok : (readPassed prog callee p >>= next).run s = .ok r) : (readPlace prog p >>= next).run s = .ok r := by
  obtain ⟨a, out⟩ := r
  obtain ⟨u, mid, read, rest⟩ := bind_success ok
  obtain ⟨t, s1, typed, after⟩ := bind_success read
  cases h : holdsPointer t with
  | false =>
    simp only [h, Bool.not_false, ite_true] at after
    cases type_readonly prog p s s1 t typed
    rw [StateT.run_bind, after]
    exact rest
  | true =>
    simp only [h, Bool.not_true, Bool.false_eq_true, ite_false] at after
    obtain ⟨_, _, _, after⟩ := bind_success after
    have last : u = t := by
      repeat' split at after
      all_goals
        repeat (first | (cases after; rfl) | (obtain ⟨_, _, _, after⟩ := bind_success after))
    exact absurd rest (fails _ _ _ (last ▸ h))

end MojoGrimoire.Check
