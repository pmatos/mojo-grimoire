import MojoGrimoire.Check.PlaceCases
import MojoGrimoire.Check.ElaborationDecl

/-!
Changing the declaration environment from a program to its elaboration
preserves the storage checks. The place, variable or scope being checked
stays explicit. Exact equalities of checker actions cover rejected inputs,
state updates and destructor instantiation events as well as acceptance. The
real place elaborator also preserves successful reads, copies and transfers.
The stored type and index shape agree even when index operands gain drops.
-/

namespace MojoGrimoire.Check.StoragePreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

/-- The declarations identify the same field types, errors and field order. -/
theorem fieldOf_eq (p : Program) (t : Ty) (f : Name) : fieldOf (elabProgram p) t f = fieldOf p t f := by
  cases t with
  | struct s => simp only [fieldOf, findStruct_eq]; cases findStruct p s <;> rfl
  | _ => rfl

theorem fieldNames_eq (p : Program) (t : Ty) : fieldNames (elabProgram p) t = fieldNames p t := by
  cases t with
  | struct s => simp only [fieldNames, findStruct_eq]; cases findStruct p s <;> rfl
  | _ => rfl

/-- The type of a nested part and the siblings left when it is filled
use the same declarations for every field on the path. -/
theorem partTy_eq (p : Program) (t : Ty) (path : Path) : partTy (elabProgram p) t path = partTy p t path := by
  induction path generalizing t with
  | nil => rfl
  | cons f tail ih => simp only [partTy, fieldOf_eq]; cases fieldOf p t f <;> simp [ih]

theorem remainder_eq (p : Program) (t : Ty) (path : Path) :
    remainder (elabProgram p) t path = remainder p t path := by
  induction path generalizing t with
  | nil => rfl
  | cons f tail ih => simp only [remainder, fieldNames_eq, fieldOf_eq, ih]

theorem initPart_eq (p : Program) (t : Ty) (paths : List Path) (q : Path) :
    initPart (elabProgram p) paths t q = initPart p paths t q := by
  simp only [initPart, partTy_eq, remainder_eq]

/-- All pieces needed to destroy a value remain the same, including when
one of its fields was itself assembled field by field. -/
theorem holdsAll_go_eq (p : Program) (t : Ty) (held : List Path) (fuel : Nat) (q : Path) :
    holdsAll.go (elabProgram p) t held fuel q = holdsAll.go p t held fuel q := by
  induction fuel generalizing q with
  | zero => rfl
  | succ n ih => simp only [holdsAll.go, fieldNames_eq, partTy_eq, ih]

theorem holdsAll_eq (p : Program) (t : Ty) (held : List Path) (q : Path) :
    holdsAll (elabProgram p) t held q = holdsAll p t held q := by
  simp only [holdsAll, holdsAll_go_eq]

theorem partlyBuilt_eq (p : Program) (t : Ty) (us hs ps : List Path) (start : Nat) :
    partlyBuilt (elabProgram p) t us hs ps start = partlyBuilt p t us hs ps start := by
  simp only [partlyBuilt, holdsAll_eq]

theorem cannotEnd_eq (p : Program) (t : Ty) (us ms hs ts ps : List Path) (start : Nat) :
    cannotEnd (elabProgram p) t us ms hs ts ps start = cannotEnd p t us ms hs ts ps start := by
  simp only [cannotEnd, partlyBuilt_eq]

/-- Looking up a place, its index shape, and its origins uses the same
types in the elaborated declaration environment. -/
theorem placeTy_eq (p : Program) (q : Place) : placeTy (elabProgram p) q = placeTy p q := by
  match q with
  | .var _ => rfl
  | .field a f => simp only [placeTy_field, placeTy_eq p a, fieldOf_eq, rejectLackedMember_eq]
  | .index a _ | .transferred a => simp only [placeTy, placeTy_eq p a]
termination_by structural q

theorem shapeOf_eq (p : Program) (q : Place) : shapeOf (elabProgram p) q = shapeOf p q := by
  match q with
  | .var _ => rfl
  | .field a _ | .transferred a => simp only [shapeOf, shapeOf_eq p a]
  | .index a _ => simp only [shapeOf, placeTy_eq, shapeOf_eq p a]
termination_by structural q

/-- Removing the operations inside subscripts keeps a place's root. -/
theorem rejectLackedMember_strip (p : Program) (q : Place) (m : Name) :
    rejectLackedMember p (stripPlace q) m = rejectLackedMember p q m := by
  cases q <;> rfl

/-- The type and shape of storage do not depend on operations inside its
subscripts. Checking the operand in a subscript remains a separate action. -/
theorem placeTy_strip (p : Program) (q : Place) : placeTy p (stripPlace q) = placeTy p q := by
  match q with
  | .var _ => rfl
  | .field a _ => simp only [stripPlace, placeTy_field, placeTy_strip p a, rejectLackedMember_strip]
  | .index a _ | .transferred a => simp only [stripPlace, placeTy, placeTy_strip p a]
termination_by structural q

theorem shapeOf_strip (p : Program) (q : Place) : shapeOf p (stripPlace q) = shapeOf p q := by
  match q with
  | .var _ => rfl
  | .field a _ | .transferred a => simp only [stripPlace, shapeOf, shapeOf_strip p a]
  | .index a _ => simp only [stripPlace, shapeOf, placeTy_strip, shapeOf_strip p a]
termination_by structural q

/-- The real elaboration of a place preserves its type and index shape,
for any liveness and deferred-load context in the elaborated declarations. -/
theorem placeTy_elabPlace (p : Program) (ctx : Ctx) (q : Place) (after : List Place) (defer : Bool) :
    placeTy (elabProgram p) (elabPlace ctx q after defer).1 = placeTy p q := by
  rw [placeTy_eq, ← placeTy_strip p (elabPlace ctx q after defer).1, stripPlace_elabPlace, placeTy_strip]

theorem shapeOf_elabPlace (p : Program) (ctx : Ctx) (q : Place) (after : List Place) (defer : Bool) :
    shapeOf (elabProgram p) (elabPlace ctx q after defer).1 = shapeOf p q := by
  rw [shapeOf_eq, ← shapeOf_strip p (elabPlace ctx q after defer).1, stripPlace_elabPlace, shapeOf_strip]

/-- Invalidating a reference or recording an indexed write uses the same
shapes in either declaration environment. -/
theorem invalidatedBy_eq (p : Program) (m : Shape) : invalidatedBy (elabProgram p) m = invalidatedBy p m := by
  simp only [invalidatedBy, shapeOf_eq]

theorem recordChange_eq (p : Program) (q : Place) (apart : Bool) :
    recordChange (elabProgram p) q apart = recordChange p q apart := by
  simp only [recordChange, shapeOf_eq, invalidatedBy_eq]

theorem requireUnchanged_eq (p : Program) (q : Place) (mark : Nat) :
    requireUnchanged (elabProgram p) q mark = requireUnchanged p q mark := by
  simp only [requireUnchanged, shapeOf_eq]

theorem subscript_eq (p : Program) (q : Place) (mark : Nat) :
    subscript (elabProgram p) q mark = subscript p q mark := by
  simp only [subscript, requireUnchanged_eq, placeTy_eq, recordChange_eq]

theorem readPlace_eq (p : Program) (q : Place) : readPlace (elabProgram p) q = readPlace p q := by
  simp only [readPlace, placeTy_eq]

theorem copyPlace_eq (p : Program) (q : Place) : copyPlace (elabProgram p) q = copyPlace p q := by
  simp only [copyPlace, readPlace_eq, requireImplicitCopy, copyingOf_eq]

theorem markMoved_eq (p : Program) (q : Place) : markMoved (elabProgram p) q = markMoved p q := by
  simp only [markMoved, initPart_eq]

theorem transferPlace_eq (p : Program) (q : Place) : transferPlace (elabProgram p) q = transferPlace p q := by
  simp only [transferPlace, requireTransferable, placeTy_eq, readPlace_eq, markMoved_eq]

/-- Every variable, field and scope receives the same end checks across
elaboration, with the exact error or final state and event history. -/
theorem checkPartEnd_eq (p : Program) (v : VarState) (path : Path) :
    checkPartEnd (elabProgram p) v path = checkPartEnd p v path := by
  simp only [checkPartEnd, cannotEnd_eq, partTy_eq]

theorem checkEnd_eq (p : Program) (v : VarState) : checkEnd (elabProgram p) v = checkEnd p v := by
  simp only [checkEnd, cannotEnd_eq]

theorem checkExit_eq (p : Program) : checkExit (elabProgram p) = checkExit p := by
  simp only [checkExit, checkEnd_eq]

theorem endScope_eq (p : Program) (n : Nat) : endScope (elabProgram p) n = endScope p n := by
  simp only [endScope, checkEnd_eq]

/-- The destruction in place of the value an assignment replaces checks the
same under the elaborated declarations. -/
theorem checkReplaced_eq (p : Program) (q : Place) (v : VarState) (path : Path) :
    checkReplaced (elabProgram p) q v path = checkReplaced p q v path := by
  simp only [checkReplaced_steps, readPlace_eq, checkPartEnd_eq]

/-- Both kinds of explicit drops yield the exact same checker action under
the elaborated declarations, including their destructor events. -/
theorem checkDrop_eq (p : Program) (q : Place) (ifPresent : Bool) (target : Option Place) :
    checkDrop (elabProgram p) q ifPresent target = checkDrop p q ifPresent target := by
  simp only [checkDrop_steps, dropCall, placeTy_eq, destructorOf_elabProgram, checkPartEnd_eq,
    markMoved_eq, checkReplaced_eq]

/-- Two checker actions have the same successful values and final states
for every initial state. Rejections may identify different source terms. -/
def SameSuccess {α : Type} (a b : CheckM α) : Prop := ∀ s, (a.run s).toOption = (b.run s).toOption

theorem SameSuccess.refl {α : Type} (a : CheckM α) : SameSuccess a a := fun _ => rfl

theorem SameSuccess.bind {α β : Type} {a b : CheckM α} {f g : α → CheckM β} (hab : SameSuccess a b)
    (hfg : ∀ v, SameSuccess (f v) (g v)) : SameSuccess (a >>= f) (b >>= g) := by
  intro s
  have eq := hab s
  cases ha : a.run s with
  | error ea =>
    cases hb : b.run s with
    | error eb => rw [StateT.run_bind, StateT.run_bind, ha, hb]; rfl
    | ok pair => simp [ha, hb, Except.toOption] at eq
  | ok pair =>
    rcases pair with ⟨v, t⟩
    cases hb : b.run s with
    | error eb => simp [ha, hb, Except.toOption] at eq
    | ok pair =>
      have same : (v, t) = pair := by simpa [ha, hb, Except.toOption] using eq
      subst pair
      rw [StateT.run_bind, StateT.run_bind, ha, hb]
      exact hfg v t

/-- A staged flow error rejects or leaves the state untouched according to
whether the checker runs it, independently of the syntax in its diagnostic. -/
theorem flowThrow_sameSuccess (e e' : CheckError) : SameSuccess (flowThrow e) (flowThrow e') := by
  intro s
  simp only [flowThrow, flowThrowAt, flowCheckAt, StateT.run_bind, StateT.run_get, pure_bind]
  split <;> rfl

/-- Annotation of an index operand preserves the path it indexes. -/
theorem indexed_strip (a : Place) : splitPlace.indexed (stripPlace a) = splitPlace.indexed a := by
  match a with
  | .var _ | .index _ _ => rfl
  | .field a _ | .transferred a => simp only [stripPlace, splitPlace.indexed, indexed_strip a]
termination_by structural a

theorem splitPlace_strip (a : Place) : splitPlace (stripPlace a) = splitPlace a := by
  match a with
  | .var _ => rfl
  | .field a _ | .index a _ | .transferred a => simp only [stripPlace, splitPlace, indexed_strip, splitPlace_strip a]
termination_by structural a

theorem requireInit_sameSuccess (v : VarState) (a b : Place) (same : splitPlace a = splitPlace b) :
    SameSuccess (requireInit v a) (requireInit v b) := by
  simp only [requireInit, same]
  split <;> first | exact SameSuccess.refl _ | exact flowThrow_sameSuccess _ _

theorem indexed_rebase (o : Place) : (a : Place) →
    splitPlace.indexed (rebase o a) = (splitPlace.indexed o || splitPlace.indexed a)
  | .var _ => by simp [rebase, splitPlace.indexed]
  | .field a _ | .transferred a => by simp only [rebase, splitPlace.indexed, indexed_rebase o a]
  | .index _ _ => by simp [rebase, splitPlace.indexed]

/-- The same place in an origin `o` of a reference splits as `o` followed by
the fields of the place up to its first subscript. -/
theorem splitPlace_rebase (o : Place) : (a : Place) →
    splitPlace (rebase o a) = if splitPlace.indexed o then splitPlace o
      else ((splitPlace o).1, (splitPlace o).2 ++ (splitPlace a).2)
  | .var _ => by simp only [rebase, splitPlace, List.append_nil]; split <;> rfl
  | .field a f => by
    simp only [rebase, splitPlace, indexed_rebase o a, splitPlace_rebase o a]
    cases splitPlace.indexed o <;> cases splitPlace.indexed a <;> simp
  | .index a _ | .transferred a => by simp only [rebase, splitPlace, splitPlace_rebase o a]

theorem forIn_requireInit_sameSuccess (os : List Place) (f g : Place → Place)
    (same : ∀ o, splitPlace (f o) = splitPlace (g o)) :
    SameSuccess (forIn (os.map f) PUnit.unit fun o (_ : PUnit) => do
        requireInit (← lookup (splitPlace o).1) o; pure (ForInStep.yield PUnit.unit))
      (forIn (os.map g) PUnit.unit fun o (_ : PUnit) => do
        requireInit (← lookup (splitPlace o).1) o; pure (ForInStep.yield PUnit.unit)) := by
  induction os with
  | nil => exact SameSuccess.refl _
  | cons o os ih =>
    simp only [List.map_cons, List.forIn_cons, same o]
    refine SameSuccess.bind (SameSuccess.bind (SameSuccess.refl _) fun v =>
      SameSuccess.bind (requireInit_sameSuccess v _ _ (same o)) fun _ => SameSuccess.refl _) ?_
    intro step
    cases step with
    | done => exact SameSuccess.refl _
    | yield => exact ih

/-- Successful reads need the same place type and the same initialization
path. Any alias is checked against the same place in its stored origins in
both actions. -/
theorem readPlace_sameSuccess (p : Program) (a b : Place) (ty : placeTy p a = placeTy p b) (same : splitPlace a = splitPlace b) :
    SameSuccess (readPlace p a) (readPlace p b) := by
  simp only [readPlace, ty, same]
  apply SameSuccess.bind (SameSuccess.refl _)
  intro t
  apply SameSuccess.bind (SameSuccess.refl _)
  intro v
  cases access : v.access with
  | alias os m sub tmp =>
    apply SameSuccess.bind (SameSuccess.refl _)
    intro st
    have origins := forIn_requireInit_sameSuccess os (rebase · a) (rebase · b) fun o => by
      simp only [splitPlace_rebase, same]
    split
    · apply SameSuccess.bind (flowThrow_sameSuccess _ _); intro
      exact SameSuccess.bind origins fun _ => SameSuccess.refl _
    · exact SameSuccess.bind origins fun _ => SameSuccess.refl _
  | _ => exact SameSuccess.bind (requireInit_sameSuccess v a b same) (fun _ => SameSuccess.refl _)

theorem copyPlace_sameSuccess (p : Program) (a b : Place) (ty : placeTy p a = placeTy p b) (same : splitPlace a = splitPlace b) :
    SameSuccess (copyPlace p a) (copyPlace p b) := by
  unfold copyPlace
  exact SameSuccess.bind (readPlace_sameSuccess p a b ty same) (fun _ => SameSuccess.refl _)

theorem transferPlace_sameSuccess (p : Program) (a b : Place) (ty : placeTy p a = placeTy p b)
    (same : splitPlace a = splitPlace b) (idx : splitPlace.indexed a = splitPlace.indexed b) :
    SameSuccess (transferPlace p a) (transferPlace p b) := by
  have require : SameSuccess (requireTransferable p a) (requireTransferable p b) := by
    simp only [requireTransferable, noOwnOrigin, ty, same, idx]
    apply SameSuccess.bind (SameSuccess.refl _); intro
    apply SameSuccess.bind (SameSuccess.refl _); intro bad
    cases bad with
    | true => intro; rfl
    | false =>
      apply SameSuccess.bind (readPlace_sameSuccess p a b ty same); intro t
      apply SameSuccess.bind (SameSuccess.refl _); intro v
      split <;> first | exact SameSuccess.refl _ | intro; rfl
  simp only [transferPlace, markMoved, same]
  exact SameSuccess.bind require (fun _ => SameSuccess.refl _)

theorem splitPlace_elabPlace (ctx : Ctx) (q : Place) (after : List Place) (defer : Bool) :
    splitPlace (elabPlace ctx q after defer).1 = splitPlace q ∧
      splitPlace.indexed (elabPlace ctx q after defer).1 = splitPlace.indexed q := by
  constructor
  · rw [← splitPlace_strip (elabPlace ctx q after defer).1, stripPlace_elabPlace, splitPlace_strip]
  · rw [← indexed_strip (elabPlace ctx q after defer).1, stripPlace_elabPlace, indexed_strip]

/-- Reading, copying and transferring a place after actual elaboration
succeed with exactly the original value and checker state. Index operand
evaluation is checked separately by the expression checker. -/
theorem uses_elabPlace (p : Program) (ctx : Ctx) (q : Place) (after : List Place) (defer : Bool) :
    let q' := (elabPlace ctx q after defer).1
    SameSuccess (readPlace (elabProgram p) q') (readPlace p q) ∧
    SameSuccess (copyPlace (elabProgram p) q') (copyPlace p q) ∧
    SameSuccess (transferPlace (elabProgram p) q') (transferPlace p q) := by
  dsimp only
  rw [readPlace_eq, copyPlace_eq, transferPlace_eq]
  have ty := placeTy_elabPlace p ctx q after defer
  rw [placeTy_eq] at ty
  obtain ⟨parts, idx⟩ := splitPlace_elabPlace ctx q after defer
  exact ⟨readPlace_sameSuccess _ _ _ ty parts, copyPlace_sameSuccess _ _ _ ty parts,
    transferPlace_sameSuccess _ _ _ ty parts idx⟩

end MojoGrimoire.Check.StoragePreservation
