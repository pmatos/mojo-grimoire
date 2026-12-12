import MojoGrimoire.Check.ArgCases
import MojoGrimoire.Check.ElaborationDropIndexLists

/-!
The `Int` fit of a place read as an assigned index: the place read is the
same check as a value, requiring the implicit copy of an `Int` checks
nothing, and any other type fails the fit with or without that copy. A unit
check followed by `pure ()` is that check; the release of a place read
destroys nothing before its subscript. These lemmas let `tracks_placeArg`
track the argument check of a place against its value check and fit.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

/-- A place read destroys nothing before its subscript. -/
theorem prePlain_place (pre : List Place) (b : Place) : prePlain pre (.place b) = true := by
  unfold prePlain
  cases pre.isEmpty <;> rfl

/-- Requiring the copy of a type that copies implicitly checks nothing. -/
theorem requireImplicitCopy_implicit (p : Program) (t : Ty) (h : copyingOf p t = .implicit) :
    requireImplicitCopy p t = pure () := by
  unfold requireImplicitCopy
  simp only [h, show (Copying.implicit != Copying.implicit) = false from rfl,
    Bool.and_false, Bool.false_eq_true, ite_false]
  funext st
  rfl

/-- An `Int` fit fails for any other type. -/
theorem fitsFail (p : Program) (fit : Fit) {t : Ty} (ht : t ≠ .int) {s lowered : State} :
    Tracks Eq (expectArg fit .int t) (do let _ ← requireImplicitCopy p t; expectArg fit .int t) s lowered := by
  have ne : (Ty.int == t) = false := beq_eq_false_iff_ne.mpr fun h => ht h.symm
  have src : ∀ st, (expectArg fit .int t).run st =
      .error (fit.misfit (CheckError.typeMismatch .int t)) := by
    intro st; unfold expectArg; simp only [ne, fnConverts_int, Bool.or_false, Bool.false_eq_true, ite_false]; rfl
  refine ⟨?_, ?_⟩
  · intro a mid run
    rw [src s] at run
    cases run
  · intro e run
    cases hc : (requireImplicitCopy p t).run lowered with
    | error e0 => exact ⟨e0, by rw [StateT.run_bind, hc]; rfl⟩
    | ok pair => exact ⟨_, by rw [StateT.run_bind, hc]; exact src pair.2⟩

/-- An `Int` fit fails for a type that is not `Int`, and so does any
requirement before it. -/
theorem expectArg_ne {fit : Fit} {t : Ty} (ht : t ≠ .int) (st : State) :
    (expectArg fit .int t).run st = .error (fit.misfit (CheckError.typeMismatch .int t)) := by
  have ne : (Ty.int == t) = false := beq_eq_false_iff_ne.mpr fun h => ht h.symm
  unfold expectArg
  simp only [ne, fnConverts_int, Bool.or_false, Bool.false_eq_true, ite_false]
  rfl

/-- An `Int` fit of a type that is not `Int` fails on both sides. -/
theorem sameSuccess_fail {fit : Fit} {t : Ty} (ht : t ≠ .int) :
    SameSuccess (expectArg fit .int t) (expectArg fit .int t) := by
  intro st
  rw [expectArg_ne ht st]

/-- Requiring an implicit copy before an `Int` fit of a type that is not
`Int` fails, just as the fit does. -/
theorem sameSuccess_copyFit_ne (p : Program) (fit : Fit) {t : Ty} (ht : t ≠ .int) :
    SameSuccess (expectArg fit .int t) (requireImplicitCopy p t >>= fun _ => expectArg fit .int t) := by
  intro st
  rw [expectArg_ne ht st]
  cases hc : (requireImplicitCopy p t).run st with
  | error e => rw [StateT.run_bind, hc]; rfl
  | ok pair =>
    rw [StateT.run_bind, hc]
    exact (congrArg Except.toOption (expectArg_ne ht pair.2)).symm

/-- Requiring an implicit copy before an `Int` fit keeps the fit. -/
theorem sameSuccess_copyFit (p : Program) (fit : Fit) (t : Ty) :
    SameSuccess (expectArg fit .int t) (requireImplicitCopy p t >>= fun _ => expectArg fit .int t) := by
  cases t with
  | int =>
    rw [requireImplicitCopy_implicit p _ rfl, pure_bind]
    have h : expectArg fit .int .int = pure () := by unfold expectArg; rfl
    rw [h]
    intro st; rfl
  | bool =>
    rw [requireImplicitCopy_implicit p _ rfl, pure_bind]
    exact sameSuccess_fail (fit := fit) (t := .bool) (by intro h; cases h)
  | noneType =>
    rw [requireImplicitCopy_implicit p _ rfl, pure_bind]
    exact sameSuccess_fail (fit := fit) (t := .noneType) (by intro h; cases h)
  | str => exact sameSuccess_copyFit_ne p fit (t := .str) (by intro h; cases h)
  | list u => exact sameSuccess_copyFit_ne p fit (t := .list u) (by intro h; cases h)
  | array u k => exact sameSuccess_copyFit_ne p fit (t := .array u k) (by intro h; cases h)
  | struct st => exact sameSuccess_copyFit_ne p fit (t := .struct st) (by intro h; cases h)
  | unknown => exact sameSuccess_copyFit_ne p fit (t := .unknown) (by intro h; cases h)
  | fn ps r e =>
    rw [requireImplicitCopy_implicit p _ rfl, pure_bind]
    exact sameSuccess_fail (fit := fit) (t := .fn ps r e) (by intro h; cases h)

/-- A unit-valued check followed by `pure ()` is that check. -/
theorem bind_unit_pure (m : CheckM Unit) : (m >>= fun _ => Pure.pure ()) = m := by
  funext st
  change ((m st).bind (fun p => (Pure.pure () : CheckM Unit) p.2)) = m st
  cases hx : m st with
  | error e => rfl
  | ok pair =>
    obtain ⟨u, st'⟩ := pair
    cases u
    rfl

end MojoGrimoire.Check.TypeCleanup
