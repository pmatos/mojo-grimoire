import MojoGrimoire.Check.Expr
import MojoGrimoire.Check.EnvCases

/-!
What the checker does with a place, one case at a time: finding a
variable, typing and shaping a place, reading and copying it, requiring
it initialized, unchanged or mutable, and locating it as an argument.
Proofs reach these functions through the lemmas here, and only these
lemmas unfold them (ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Finding a variable gives the innermost one of its name and changes
nothing. -/
theorem findVar_run (x : Name) (s : State) :
    (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl

/-- Looking up a variable gives the innermost one of its name, and fails
when there is none; it changes nothing. -/
theorem lookup_run (x : Name) (s : State) :
    (lookup x).run s = match s.vars.find? (·.name == x) with
      | some v => .ok (v, s)
      | none => .error (.unknownVariable x) := by
  unfold lookup
  rw [StateT.run_bind, findVar_run]
  cases s.vars.find? (·.name == x) <;> rfl

theorem placeTy_var (prog : Program) (x : Name) : placeTy prog (.var x) = (do pure (← lookup x).ty) := by
  first | (rw [placeTy]; done) | (rw [placeTy]; rfl) | (unfold placeTy; rfl) | (rw [placeTy] <;> (intros; contradiction))

theorem placeTy_field (prog : Program) (q : Place) (f : Name) :
    placeTy prog (.field q f) = (do StateT.lift (fieldOf prog (← placeTy prog q) f)) := by
  rw [placeTy]; rfl

theorem placeTy_index (prog : Program) (q : Place) (i : Expr) :
    placeTy prog (.index q i) = (do StateT.lift (indexedOf (← placeTy prog q))) := by
  rw [placeTy]; rfl

theorem placeTy_transferred (prog : Program) (q : Place) :
    placeTy prog (.transferred q) = placeTy prog q := by
  first | (rw [placeTy]; done) | (rw [placeTy]; rfl) | (unfold placeTy; rfl) | (rw [placeTy] <;> (intros; contradiction))

theorem shapeOf_var (prog : Program) (x : Name) : shapeOf prog (.var x) = pure (x, []) := by
  first | (rw [shapeOf]; done) | (rw [shapeOf]; rfl) | (unfold shapeOf; rfl) | (rw [shapeOf] <;> (intros; contradiction))

theorem shapeOf_field (prog : Program) (q : Place) (f : Name) :
    shapeOf prog (.field q f) = (do
      let (x, steps) ← shapeOf prog q
      pure (x, steps ++ [.field f])) := by
  first | (rw [shapeOf]; done) | (rw [shapeOf]; rfl) | (unfold shapeOf; rfl) | (rw [shapeOf] <;> (intros; contradiction))

theorem shapeOf_index (prog : Program) (q : Place) (i : Expr) :
    shapeOf prog (.index q i) = (do
      let (x, steps) ← shapeOf prog q
      let step := match ← placeTy prog q with
        | .list _ => ShapeStep.listElem
        | .int => .intElem
        | _ => .arrayElem
      pure (x, steps ++ [step])) := by
  rw [shapeOf]; rfl

theorem shapeOf_transferred (prog : Program) (q : Place) :
    shapeOf prog (.transferred q) = shapeOf prog q := by
  first | (rw [shapeOf]; done) | (rw [shapeOf]; rfl) | (unfold shapeOf; rfl) | (rw [shapeOf] <;> (intros; contradiction))

theorem splitPlace_var (x : Name) : splitPlace (.var x) = (x, []) := by
  first | (rw [splitPlace]; done) | (rw [splitPlace]; rfl) | (unfold splitPlace; rfl) | (rw [splitPlace] <;> (intros; contradiction))

theorem splitPlace_field (q : Place) (f : Name) :
    splitPlace (.field q f) =
      if splitPlace.indexed q then splitPlace q else ((splitPlace q).1, (splitPlace q).2 ++ [f]) := by
  first | (rw [splitPlace]; done) | (rw [splitPlace]; rfl) | (unfold splitPlace; rfl) | (rw [splitPlace] <;> (intros; contradiction))

theorem indexed_var (x : Name) : splitPlace.indexed (.var x) = false := by
  first | (rw [splitPlace.indexed]; done) | (rw [splitPlace.indexed]; rfl) | (unfold splitPlace.indexed; rfl) | (rw [splitPlace.indexed] <;> (intros; contradiction))

theorem indexed_field (q : Place) (f : Name) : splitPlace.indexed (.field q f) = splitPlace.indexed q := by
  first | (rw [splitPlace.indexed]; done) | (rw [splitPlace.indexed]; rfl) | (unfold splitPlace.indexed; rfl) | (rw [splitPlace.indexed] <;> (intros; contradiction))

theorem indicesOf_atVar (prog : Program) (x : Name) : indicesOf prog (.var x) = pure () := by
  first | (rw [indicesOf]; done) | (rw [indicesOf]; rfl) | (unfold indicesOf; rfl) | (rw [indicesOf] <;> (intros; contradiction))

theorem indicesOf_atField (prog : Program) (q : Place) (f : Name) :
    indicesOf prog (.field q f) = indicesOf prog q := by
  first | (rw [indicesOf]; done) | (rw [indicesOf]; rfl) | (unfold indicesOf; rfl) | (rw [indicesOf] <;> (intros; contradiction))

/-- Checking the indices of a place types it first, as the compiler does,
unless a getter reads it, then checks its indices. -/
theorem checkIndices_eq (prog : Program) (p : Place) :
    checkIndices prog p = typedFirst (do unless ← throughGetter prog p do typePlace prog p) (indicesOf prog p) := by
  first | (rw [checkIndices]; done) | (rw [checkIndices]; rfl) | (unfold checkIndices; rfl) | (rw [checkIndices] <;> (intros; contradiction))

/-- Requiring a place initialized checks, in the flow phase, that no part
of it is uninitialized, moved out or built from its fields. -/
theorem requireInit_eq (v : VarState) (p : Place) :
    requireInit v p =
      if initialized v.uninit (splitPlace p).2 && !(v.moved ++ v.pieces).any ((splitPlace p).2.isPrefixOf ·)
      then pure () else flowThrow (.uninitializedUse p) := by
  first | (rw [requireInit]; done) | (rw [requireInit]; rfl) | (unfold requireInit; rfl) | (rw [requireInit] <;> (intros; contradiction))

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
reference, the reference valid and every place it may point into
initialized. -/
theorem readPlace_eq (prog : Program) (p : Place) :
    readPlace prog p = (do
      let t ← placeTy prog p
      let v ← lookup (splitPlace p).1
      match v.access with
      | .alias os _ _ _ =>
        let s ← get
        if s.stale.contains v.name || s.interior.contains v.name then
          flowThrow (CheckError.invalidatedReference p)
        for o in os do requireInit (← lookup (splitPlace o).1) o
      | _ => requireInit v p
      pure t) := by
  rw [readPlace]; rfl

theorem copyPlace_eq (prog : Program) (p : Place) :
    copyPlace prog p = (do
      let t ← readPlace prog p
      requireImplicitCopy prog t
      pure t) := by
  first | (rw [copyPlace]; done) | (rw [copyPlace]; rfl) | (unfold copyPlace; rfl) | (rw [copyPlace] <;> (intros; contradiction))

theorem usePlace_true (prog : Program) (p : Place) : usePlace prog true p = readPlace prog p := by
  rw [usePlace]; rfl

theorem usePlace_false (prog : Program) (p : Place) : usePlace prog false p = copyPlace prog p := by
  rw [usePlace]; rfl

/-- A place whose shape is the same in every state, as that of a variable
and its fields is, and has no element of an `Int`, is not read through
one. -/
theorem intIndexed_of_shape (prog : Program) {p : Place} {x : Name} {fs : List ShapeStep}
    (shape : shapeOf prog p = pure (x, fs)) (none : fs.contains .intElem = false) :
    intIndexed prog p = pure false := by
  unfold intIndexed
  rw [shape]
  funext st
  simp [none]
  rfl

/-- A place not read through the element of an `Int` rejects nothing on
that count. -/
theorem rejectIntElem_of_not (prog : Program) {p : Place} (check : CheckM Unit)
    (not : intIndexed prog p = pure false) : rejectIntElem prog p check = pure () := by
  unfold rejectIntElem
  rw [not]
  rfl

/-- Requiring a place mutable finds its variable, and rejects unless its
access may change and the place is not reached through a transfer. -/
theorem requireMutable_eq (p : Place) (fit : Fit) :
    requireMutable p fit = (do
      let v ← lookup (splitPlace p).1
      unless v.access.canChange && !throughTransfer p do
        throw (fit.misfit (CheckError.immutablePlace p))) := by
  first | (rw [requireMutable]; done) | (rw [requireMutable]; rfl) | (unfold requireMutable; rfl) | (rw [requireMutable] <;> (intros; contradiction))

theorem canChange_readOnly : Access.canChange .readOnly = false := rfl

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
their shapes, lent mutably only to a `ref` parameter. -/
theorem passedPlace_eq (prog : Program) (c : Conv) (p : Place) :
    passedPlace prog c p = (do
      let places := resolvePlace (← get).vars p
      let shapes ← places.mapM (placeShape prog)
      pure { conv := c, place := p, places, shapes, lent := c == .ref && (← subscriptsMutable p) }) := by
  first | (rw [passedPlace]; done) | (rw [passedPlace]; rfl) | (unfold passedPlace; rfl) | (rw [passedPlace] <;> (intros; contradiction))

theorem placeShape_eq (prog : Program) (p : Place) :
    placeShape prog p = tryCatch (do pure (some (← shapeOf prog p))) fun _ => pure none := by
  first | (rw [placeShape]; done) | (rw [placeShape]; rfl) | (unfold placeShape; rfl) | (rw [placeShape] <;> (intros; contradiction))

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

end MojoGrimoire.Check
