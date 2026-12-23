import MojoGrimoire.Check.Expr
import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoire.Check.Methods

/-!
What the checks of a place do, one case at a time (ADR-2026-12-04-1042):
finding and looking up a variable, typing, shaping, splitting and reading
a place, requiring it initialized, unchanged or mutable, locating it as an
argument, and the indices of a place, its subscript and the missing getter
of a read subscript of a struct with a setter and no getter, with the check
that rejects it (#298). The proofs this change adds or rewrites reach these
functions only through these lemmas, never by unfolding them; under the
ADR, an older proof that was not touched may still unfold one.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Looking up a variable gives the innermost one of its name, and fails
when there is none; it changes nothing. -/
theorem lookup_run (x : Name) (s : State) :
    (lookup x).run s = match s.vars.find? (·.name == x) with
      | some v => .ok (v, s)
      | none => .error (.unknownVariable x) := by
  unfold lookup
  rw [StateT.run_bind, findVar_run]
  cases s.vars.find? (·.name == x) <;> rfl

theorem placeTy_field (prog : Program) (q : Place) (f : Name) :
    placeTy prog (.field q f) = (do StateT.lift (fieldOf prog (← placeTy prog q) f)) := by
  rw [placeTy]; rfl

theorem shapeOf_index (prog : Program) (q : Place) (i : Expr) :
    shapeOf prog (.index q i) = (do
      let (x, steps) ← shapeOf prog q
      let step := match ← placeTy prog q with
        | .list _ => ShapeStep.listElem
        | .int => .intElem
        | _ => .arrayElem
      pure (x, steps ++ [step])) := by
  rw [shapeOf]; rfl

theorem indexed_field (q : Place) (f : Name) : splitPlace.indexed (.field q f) = splitPlace.indexed q := by
  first | (rw [splitPlace.indexed]; done) | (rw [splitPlace.indexed]; rfl) | (unfold splitPlace.indexed; rfl) | (rw [splitPlace.indexed] <;> (intros; contradiction))

theorem indicesOf_atField (prog : Program) (typed : Bool) (q : Place) (f : Name) :
    indicesOf prog typed (.field q f) = indicesOf prog typed q := by
  first | (rw [indicesOf]; done) | (rw [indicesOf]; rfl) | (unfold indicesOf; rfl) | (rw [indicesOf] <;> (intros; contradiction))

/-- A rejection of the flow phase rejects where ownership is validated, on
a reachable path, and changes nothing elsewhere. -/
theorem flowThrow_run (err : CheckError) (s : State) :
    (flowThrow err).run s =
      if (s.live && (s.phase == .flow || s.allChecks)) = true then .error err else .ok ((), s) := by
  have k : (Stage.uses == Stage.uses || s.stage == .ends) = true := by
    rw [show (Stage.uses == Stage.uses) = true from rfl]; rfl
  show (if (s.live && (s.phase == .flow || s.allChecks) && (Stage.uses == .uses || s.stage == .ends)) = true
    then throw err else pure () : CheckM Unit).run s = _
  rw [k, Bool.and_true]
  split <;> rfl

/-- Reading a place types it, then requires it initialized, or, through a
reference, the reference valid and the same place in every place it may
point into initialized. -/
theorem readPlace_eq (prog : Program) (p : Place) :
    readPlace prog p = (do
      let t ← placeTy prog p
      let v ← lookup (splitPlace p).1
      match v.access with
      | .alias os _ _ _ =>
        let s ← get
        if s.stale.contains v.name || s.interior.contains v.name then
          flowThrow (CheckError.invalidatedReference p)
        for o in os.map (rebase · p) do requireInit (← lookup (splitPlace o).1) o
      | _ => requireInit v p
      pure t) := by
  rw [readPlace]; rfl

/-- A place not read through the element of an `Int` rejects nothing on
that count. -/
theorem rejectIntElem_of_not (prog : Program) {p : Place} (check : CheckM Unit)
    (not : intIndexed prog p = pure false) : rejectIntElem prog p check = pure () := by
  unfold rejectIntElem
  rw [not]
  rfl

/-- Requiring a place unchanged since the `k`th change looks, if anything
changed since, at the shape of each place it may be, and rejects in the
flow phase when a change invalidated one. -/
theorem requireUnchanged_eq (prog : Program) (p : Place) (k : Nat) :
    requireUnchanged prog p k = (do
      let s ← get
      let later := s.changes.drop k
      unless later.isEmpty do
        for q in resolvePlace s.vars p do
          let o ← shapeOf prog q
          if later.any (invalidates · o) then flowThrow (CheckError.invalidatedReference p)) := by
  first | (rw [requireUnchanged]; done) | (rw [requireUnchanged]; rfl) | (unfold requireUnchanged; rfl) | (rw [requireUnchanged] <;> (intros; contradiction))

/-- A place passed to a call is passed as the places it may be, with
their shapes and whether it is lent mutably. -/
theorem passedPlace_eq (prog : Program) (c : Conv) (p : Place) :
    passedPlace prog c p = (do
      let places := resolvePlace (← get).vars p
      let shapes ← places.mapM (placeShape prog)
      pure { conv := c, place := p, places, shapes, lent := lentMutably c places (← subscriptsMutable p) }) := by
  first | (rw [passedPlace]; done) | (rw [passedPlace]; rfl) | (unfold passedPlace; rfl) | (rw [passedPlace] <;> (intros; contradiction))

/-- A place reached through `q^` is not passed on mutably; any other is
when its variable may change. -/
theorem subscriptsMutable_eq (p : Place) :
    subscriptsMutable p = (if throughTransfer p then pure false else mayChange p) := by
  unfold subscriptsMutable; split <;> simp [*]

/-- A place may change when its variable is found and its access lets a
subscript change it. -/
theorem mayChange_eq (p : Place) :
    mayChange p = (do pure ((← findVar (splitPlace p).1).any (·.access.subscriptsMutable))) := by
  rw [mayChange]

/-- The subscript `p[i]`, once its index is evaluated, requires that no
later change invalidates `p`, and records a change of an array that may
change. -/
theorem subscript_def (prog : Program) (p : Place) (k : Nat) :
    subscript prog p k = (do
      requireUnchanged prog p k
      unless ← subscriptsMutable p do return
      if (← placeTy prog p) matches .array .. then recordChange prog p true) := by
  simp only [subscript]
  rfl

/-- Typing a place that is a field types the place it is in and then its
own type. -/
theorem typePlace_field (prog : Program) (p : Place) (f : Name) :
    typePlace prog (.field p f) = (do typePlace prog p; let _ ← placeTy prog (.field p f)) := by
  simp only [typePlace]

/-- Typing a place that is a subscript types the place it indexes, rejects
a receiver whose type has a setter and no getter, then checks its index and
gives the type of the element read. -/
theorem typePlace_index (prog : Program) (p : Place) (i : Expr) :
    typePlace prog (.index p i) = (do
      typePlace prog p
      let t ← placeTy prog p
      rejectMissingGetter prog (some t)
      let _ ← lift (indexedOf t)
      checkIndex prog (some t) i
      let _ ← placeTy prog (.index p i)) := by
  simp only [typePlace]

/-- Typing a transferred place types the place, and rejects a transfer of
a place with no origin of its own, or one that may not change, unless
values of its type are used by value. -/
theorem typePlace_transferred (prog : Program) (p : Place) :
    typePlace prog (.transferred p) = (do
      typePlace prog p
      unless byValueIn prog (← placeTy prog p) do
        if ← noOwnOrigin p then throw (CheckError.transferFromElement p)
        unless (← lookup (splitPlace p).1).access.canChange do
          throw (CheckError.transferFromBorrowed p)) := by
  simp only [typePlace]

/-- The indices of a subscript are those of the place it indexes, then, when
it is typed, the type of that place, which can be indexed, then its own index, checked as an `Int`. A receiver whose type has a setter and no
getter is rejected first. A change of an array that may change is
recorded, and a constant index that is negative or past the last element is
rejected once the index is evaluated. -/
theorem indicesOf_index (prog : Program) (typed : Bool) (p : Place) (i : Expr) :
    indicesOf prog typed (.index p i) = (do
      indicesOf prog typed p
      (if typed then do
        let t ← placeTy prog p
        rejectMissingGetter prog (some t)
        let _ ← lift (indexedOf t) else pure () : CheckM Unit)
      let base ← operandTy prog (.place p)
      rejectMissingGetter prog base
      let k ← mark
      checkIndex prog base i
      subscript prog p k
      if let some k := (constInt i).map wrap then
        let n := fixedLength (← placeTy prog p)
        if k < 0 then
          let err := CheckError.negativeIndex (.index p i)
          if n.isSome then instThrow err else instRecord (.fail err)
        if let some n := n then
          if n ≤ k then instThrow (CheckError.constantIndexOutOfBounds (.index p i))) := by
  simp only [indicesOf]
  rfl
