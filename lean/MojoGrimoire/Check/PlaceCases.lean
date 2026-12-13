import MojoGrimoire.Check.Expr
import MojoGrimoire.Check.EnvCases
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
    placeTy prog (.field q f) =
      (do rejectLackedMember prog q f; StateT.lift (fieldOf prog (← placeTy prog q) f)) := by
  rw [placeTy]; rfl

theorem placeTy_index (prog : Program) (q : Place) (i : Expr) :
    placeTy prog (.index q i) = (do StateT.lift (indexedOf (← placeTy prog q))) := by
  rw [placeTy]; rfl

/-- A member of a place that has a type passes the check of a lacked
member: a struct's name with no variable in scope has no type. -/
theorem rejectLackedMember_typed (prog : Program) (p : Place) (m : Name) (s out : State) (t : Ty)
    (typed : (placeTy prog p).run s = .ok (t, out)) :
    (rejectLackedMember prog p m).run s = .ok ((), s) := by
  rw [rejectLackedMember_run]
  cases p with
  | var x =>
    rw [placeTy_var, StateT.run_bind, lookup_run] at typed
    cases h : s.vars.find? (·.name == x) with
    | some v => simp [h]
    | none => rw [h] at typed; cases typed
  | field _ _ | index _ _ | transferred _ => rfl

/-- The check that a copy is not of `None`: a lacked `copy` first, then the
type that a probe of the place finds. -/
theorem rejectNoneCopy_run (prog : Program) (p : Place) (typing : CheckM Unit) (s : State) :
    (rejectNoneCopy prog p typing).run s =
      ((rejectLackedMember prog p "copy").run s).bind fun pass =>
        ((tryCatch (inTypePhase (do typing; placeTy prog p)) fun _ => pure .unknown : CheckM Ty).run
          pass.2).bind fun pair =>
          if pair.1 == .noneType then .error (.unknownAttribute (typeName pair.1) "copy")
          else .ok ((), pass.2) := by
  change ((rejectLackedMember prog p "copy").run s).bind _ = _
  cases (rejectLackedMember prog p "copy").run s with
  | error e => rfl
  | ok pass =>
    change ((tryCatch (inTypePhase (do typing; placeTy prog p)) fun _ => pure .unknown : CheckM Ty).run
      pass.2).bind _ = _
    cases h : (tryCatch (inTypePhase (do typing; placeTy prog p)) fun _ => pure .unknown : CheckM Ty).run
      pass.2 with
    | error e => simp only [Except.bind, h]
    | ok pair => simp only [Except.bind, h]; split <;> rfl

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

theorem indicesOf_atVar (prog : Program) (typed : Bool) (x : Name) :
    indicesOf prog typed (.var x) = pure () := by
  first | (rw [indicesOf]; done) | (rw [indicesOf]; rfl) | (unfold indicesOf; rfl) | (rw [indicesOf] <;> (intros; contradiction))

theorem indicesOf_atField (prog : Program) (typed : Bool) (q : Place) (f : Name) :
    indicesOf prog typed (.field q f) = indicesOf prog typed q := by
  first | (rw [indicesOf]; done) | (rw [indicesOf]; rfl) | (unfold indicesOf; rfl) | (rw [indicesOf] <;> (intros; contradiction))

/-- Checking the indices of a place types each place it indexes before
its index, unless a getter reads it. -/
theorem checkIndices_eq (prog : Program) (p : Place) :
    checkIndices prog p = (do indicesOf prog (!(← throughGetter prog p)) p) := by
  first | (rw [checkIndices]; done) | (rw [checkIndices]; rfl) | (unfold checkIndices; rfl) | (rw [checkIndices] <;> (intros; contradiction))

/-- A variable's element goes through no getter when the variable's type,
found or not, declares neither `__getitem__` nor `__setitem__`. -/
theorem throughGetter_index_var (prog : Program) (x : Name) (i : Expr) (s : State) {t : Ty}
    (ty : (tryCatch (placeTy prog (.var x)) (fun _ => pure Ty.unknown) : CheckM Ty).run s = .ok (t, s))
    (getter : hasMethod prog t "__getitem__" = false) (setter : hasMethod prog t "__setitem__" = false) :
    (throughGetter prog (.index (.var x) i)).run s = .ok (false, s) := by
  rw [throughGetter, StateT.run_bind, ty]
  show (if (hasMethod prog t "__getitem__" || hasMethod prog t "__setitem__") = true then
    (pure true : CheckM Bool) else pure false).run s = _
  rw [getter, setter]
  rfl

/-- A variable goes through no getter. -/
theorem checkIndices_var (prog : Program) (x : Name) : checkIndices prog (.var x) = pure () := by
  rw [checkIndices_eq]
  simp only [throughGetter, indicesOf_atVar]
  rfl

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

theorem missingGetter_none (prog : Program) (r : List Name) : missingGetter prog r none = none := rfl

/-- The missing getter of a read subscript of type `t`: the error of the
setter's resolution, or else `missingMethod` of `__getitem__`, when `t`
declares a setter and no getter, and none otherwise. -/
theorem missingGetter_some (prog : Program) (r : List Name) (t : Ty) :
    missingGetter prog r (some t) =
      (if hasMethod prog t "__setitem__" then
        (lacks prog "__getitem__" (some t)).map fun err => (structMisfit prog r t "__setitem__").getD err
      else none) :=
  rfl

/-- The check of a read subscript looks for its missing getter from the
structs that the state says the declarations resolve in their order. -/
theorem rejectMissingGetter_run (prog : Program) (t : Option Ty) (s : State) :
    (rejectMissingGetter prog t).run s =
      (match missingGetter prog s.resolved t with
        | some err => throw err
        | none => pure () : CheckM Unit).run s := rfl

/-- The check rejects the error of a read subscript when there is one. -/
theorem rejectMissingGetter_some (prog : Program) {t : Option Ty} {err : CheckError} {s : State}
    (h : missingGetter prog s.resolved t = some err) :
    (rejectMissingGetter prog t).run s = .error err := by
  rw [rejectMissingGetter_run, h]
  rfl

/-- The check does nothing when a read subscript has no missing getter. -/
theorem rejectMissingGetter_none (prog : Program) {t : Option Ty} {s : State}
    (h : missingGetter prog s.resolved t = none) :
    (rejectMissingGetter prog t).run s = .ok ((), s) := by
  rw [rejectMissingGetter_run, h]
  rfl

/-- The check does nothing for a type that has no missing getter, whatever
the structs resolved. -/
theorem rejectMissingGetter_never (prog : Program) {t : Option Ty}
    (h : ∀ r, missingGetter prog r t = none) : rejectMissingGetter prog t = pure () := by
  apply StateT.ext
  intro s
  rw [rejectMissingGetter_none prog (h s.resolved)]
  rfl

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

/-- A list has no setter, so reading a subscript of a list has no missing
getter. -/
theorem rejectMissingGetter_list (prog : Program) (u : Ty) :
    rejectMissingGetter prog (some (.list u)) = pure () := by
  apply rejectMissingGetter_never
  intro r
  rw [missingGetter_some]
  have h : hasMethod prog (.list u) "__setitem__" = false := by
    simp only [hasMethod]
    decide
  rw [h]
  rfl

/-- Typing a place that is a variable looks the variable up. -/
theorem typePlace_var (prog : Program) (x : Name) :
    typePlace prog (.var x) = (do let _ ← lookup x) := by
  simp only [typePlace]

/-- Typing a place that is a field rejects a member that a struct's name
lacks, types the place it is in and then its own type. -/
theorem typePlace_field (prog : Program) (p : Place) (f : Name) :
    typePlace prog (.field p f) =
      (do rejectLackedMember prog p f; typePlace prog p; let _ ← placeTy prog (.field p f)) := by
  simp only [typePlace]; rfl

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

/-- The indices of a transferred place: it needs an origin of its own, its
indices are checked, and its value must be transferable. -/
theorem indicesOf_transferred (prog : Program) (typed : Bool) (p : Place) :
    indicesOf prog typed (.transferred p) = (do
      requireOwnOrigin prog p
      indicesOf prog typed p
      let _ ← requireTransferable prog p) := by
  simp only [indicesOf]
