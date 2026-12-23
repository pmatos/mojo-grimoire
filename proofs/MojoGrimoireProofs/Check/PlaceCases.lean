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

/-- Finding a variable gives the innermost one of its name and changes
nothing. -/
theorem findVar_run (x : Name) (s : State) :
    (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl

theorem placeTy_var (prog : Program) (x : Name) : placeTy prog (.var x) = (do pure (← lookup x).ty) := by
  first | (rw [placeTy]; done) | (rw [placeTy]; rfl) | (unfold placeTy; rfl) | (rw [placeTy] <;> (intros; contradiction))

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

theorem indicesOf_atVar (prog : Program) (typed : Bool) (x : Name) :
    indicesOf prog typed (.var x) = pure () := by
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

/-- Requiring a place mutable finds its variable, and rejects unless its
access may change and the place is not reached through a transfer. -/
theorem requireMutable_eq (p : Place) (fit : Fit) :
    requireMutable p fit = (do
      let v ← lookup (splitPlace p).1
      unless v.access.canChange && !throughTransfer p do
        throw (fit.misfit (CheckError.immutablePlace p))) := by
  first | (rw [requireMutable]; done) | (rw [requireMutable]; rfl) | (unfold requireMutable; rfl) | (rw [requireMutable] <;> (intros; contradiction))

theorem canChange_readOnly : Access.canChange .readOnly = false := rfl

theorem placeShape_eq (prog : Program) (p : Place) :
    placeShape prog p = tryCatch (do pure (some (← shapeOf prog p))) fun _ => pure none := by
  first | (rw [placeShape]; done) | (rw [placeShape]; rfl) | (unfold placeShape; rfl) | (rw [placeShape] <;> (intros; contradiction))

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

/-- The indices of a transferred place: it needs an origin of its own, its
indices are checked, and its value must be transferable. -/
theorem indicesOf_transferred (prog : Program) (typed : Bool) (p : Place) :
    indicesOf prog typed (.transferred p) = (do
      requireOwnOrigin prog p
      indicesOf prog typed p
      let _ ← requireTransferable prog p) := by
  simp only [indicesOf]
