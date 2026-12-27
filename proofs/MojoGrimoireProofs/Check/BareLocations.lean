import MojoGrimoire.Check.PointerCalls

/-!
The locations that a call of a function of the program passes. Only the
call of a closure passes what a closure refers to (`PassedLoc.passedTo`),
so for any other callee the names of the parameters say nothing about
which locations clash (#1822). Nor does it leave out any location, unless
its first parameter holds a pointer (`callLocations`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The location `l` without the name of its parameter, as one that no
closure captured. -/
def PassedLoc.bare (l : PassedLoc) : PassedLoc :=
  { l with param := "", captured := false }

/-- The location `l` without the name of its parameter. -/
def PassedLoc.unnamed (l : PassedLoc) : PassedLoc :=
  { l with param := "" }

/-- The names of parameters say nothing about which locations clash. -/
theorem checkExclusive_unnamed (locs : List PassedLoc) :
    checkExclusive (locs.map PassedLoc.unnamed) = checkExclusive locs := by
  have go : ∀ locs seen : List PassedLoc,
      checkExclusive.go (locs.map PassedLoc.unnamed) (seen.map PassedLoc.unnamed) = checkExclusive.go locs seen := by
    intro locs
    induction locs with
    | nil => intro seen; rfl
    | cons l rest ih =>
      intro seen
      have next := ih (l :: seen)
      rw [List.map_cons] at next
      rw [List.map_cons]
      simp only [checkExclusive.go, next, ← List.map_append, List.any_map]
      rfl
  unfold checkExclusive
  rw [List.findSome?_map, ← go locs []]
  rfl

/-- A callee that is no method passes no location that a closure captured. -/
theorem passedTo_function {f : Name} (function : calleeMethod f = none) (l : PassedLoc) :
    (l.passedTo f).unnamed = l.bare := by
  simp only [PassedLoc.passedTo, function, PassedLoc.unnamed, PassedLoc.bare, Option.any_none, Bool.false_and]

/-- So a call of such a callee whose parameters hold no pointer compares its
locations as they are, whatever the parameters are named. -/
theorem checkExclusive_call {f : Name} (function : calleeMethod f = none) {ps : List Param}
    (plain : ∀ p ∈ ps, holdsPointer p.ty = false) (locs : List PassedLoc) :
    checkExclusive (callLocations f ps locs) = checkExclusive (locs.map PassedLoc.bare) := by
  have all : callLocations f ps locs = locs.map (·.passedTo f) := by
    unfold callLocations
    cases ps with
    | nil => rfl
    | cons p rest => simp only [plain p (.head _), Bool.false_and, Bool.false_eq_true, ite_false]
  rw [all, ← checkExclusive_unnamed, List.map_map]
  exact congrArg (fun g => checkExclusive (locs.map g)) (funext (passedTo_function function))

end MojoGrimoire.Check
