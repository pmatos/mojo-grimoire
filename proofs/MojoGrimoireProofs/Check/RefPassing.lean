import MojoGrimoireProofs.Check.ChangeRecords
import MojoGrimoireProofs.Check.RefWrites
import MojoGrimoireProofs.Check.ArgCases

/-!
How the checker locates a variable `r` bound with `ref` to a variable `y`
that is passed `mut` to a call, and what it records. `r` is passed as the
location `y`, whole (`passedPlace_refVar`), so the check of exclusivity
compares it with the other locations of the call as `y`. A location passed
`mut` that the check accepts clashes with no other
(`checkExclusive_apart`), so the check rejects the locations of
`two(x, r)`, with `r` bound to `x` (`checkExclusive_refVar_origin`), as it
rejects any two locations that may both be `x` whole, one of them passed
`mut` (`checkExclusive_same`). A call records a change of each place passed
`mut` (`changedArgs_cons_mutable_place`), and a change of `r` is recorded
on `y` (`changePlace_refVar`).

These are facts about the parts of a call. The proof of references to
`Int` and `Bool` (`RefFunctions`, the feature PR of step 2 of #37)
composes them over the whole call. They admit no new program.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- Matching a value bound to a parameter changes nothing. -/
theorem expectBound_readonly (prog : Program) (fit : Fit) (t u : Ty) : ReadOnly (expectBound prog fit t u) := by
  unfold expectBound
  split
  · exact Preserves.pure _
  · split
    · intro s t a bad; contradiction
    · exact readonly_expect fit t u

/-- A variable is located at its own shape, whole. -/
theorem placeShape_var (prog : Program) (x : Name) : placeShape prog (.var x) = pure (some (x, [])) := rfl

/-- A variable bound with `ref` to the variable `y`, passed as a location,
is passed as `y`, whole. -/
theorem passedPlace_refVar (prog : Program) (c : Conv) {s : State} {r y : Name} {v : VarState}
    {ss : List Shape} {m tmp : Bool} (found : s.vars.find? (·.name == r) = some v)
    (access : v.access = .alias [.var y] ss m tmp) (whole : VarOrigins s.vars) :
    (passedPlace prog c (.var r)).run s =
      .ok ({ conv := c, place := .var r, places := [.var y], shapes := [some (y, [])] }, s) := by
  have shape := whole.single found access
  subst shape
  have through : throughPart s.vars (.var r) = false := by
    obtain ⟨n, t, a, u, mo, pi, i1, i2⟩ := v
    dsimp only at access
    subst access
    unfold throughPart
    rw [splitPlace_var, found]
    rfl
  rw [passedPlace_eq _ _ _ through, resolvePlace_refVar found access]
  rfl

/-- A variable that is no reference bound with `ref`, passed as a location,
is passed as itself, whole. -/
theorem passedPlace_plainVar (prog : Program) (c : Conv) {s : State} {y : Name}
    (plain : ∀ w, s.vars.find? (·.name == y) = some w → ∀ os ss m tmp, w.access ≠ .alias os ss m tmp) :
    (passedPlace prog c (.var y)).run s =
      .ok ({ conv := c, place := .var y, places := [.var y], shapes := [some (y, [])] }, s) := by
  have through : throughPart s.vars (.var y) = false := by
    unfold throughPart
    rw [splitPlace_var]
    split
    · next found => exact absurd rfl (plain _ found _ _ _ _)
    · rfl
  rw [passedPlace_eq _ _ _ through, resolvePlace_plain fun u seen => by
    rw [splitPlace_var] at seen
    have direct := plain u seen
    cases h : u.access <;> simp
    exact direct _ _ _ _ h]
  rfl

/-- A variable passed `mut` is passed as a location, the places it may be. -/
theorem locationArgs_mutVar (prog : Program) (n : Name) (t : Ty) (prms : List Param) (x : Name)
    (args : List Expr) (noView : isView t = false) (own : (n == joinedParam) = false) (plain : holdsPointer t = false) :
    locationArgs prog (⟨.mutable, n, t⟩ :: prms) (.place (.var x) :: args) = (do
      let rest ← locationArgs prog prms args
      pure ({ ← passedPlace prog .mutable (.var x) with param := n } :: rest)) := by
  rw [locationArgs_cons _ _ _ _ _ noView own plain]
  simp [passedByValue, intElemBool_var]

/-- Where the exclusivity check accepts the locations of a call, a location
passed `mut`, that no closure captured, clashes with no other location of the call. -/
theorem checkExclusive_apart {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post) (mutable : l.conv = .mutable) (own : l.captured = false) :
    ∀ a ∈ l.located, ∀ b ∈ o.located, clashes a.1 a.2 b.1 b.2 = false := by
  have go : ∀ (pre seen : List PassedLoc) (s : State),
      (checkExclusive.go (pre ++ l :: post) seen).run s = .ok ((), out) → o ∈ seen ++ pre ++ post →
      ∀ a ∈ l.located, ∀ b ∈ o.located, clashes a.1 a.2 b.1 b.2 = false := by
    intro pre
    induction pre with
    | nil =>
      intro seen s run mem a inL b inO
      simp only [List.nil_append, checkExclusive.go] at run
      split at run
      · obtain ⟨_, _, never, _⟩ := bind_success run
        cases never
      · rename_i fine
        simp only [mutable, own, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_eq_true,
          List.any_eq_false] at fine
        have each := fine o (by simpa using mem) a inL b inO
        simpa using each
    | cons p rest ih =>
      intro seen s run mem
      simp only [List.cons_append, checkExclusive.go] at run
      split at run
      · obtain ⟨_, _, never, _⟩ := bind_success run
        cases never
      · refine ih (p :: seen) s run ?_
        simp only [List.mem_append, List.mem_cons] at mem ⊢
        rcases mem with (h | h | h) | h <;> simp [h]
  subst split
  unfold checkExclusive at ok
  split at ok
  · obtain ⟨_, _, never, _⟩ := bind_success ok
    cases never
  · exact go pre [] s ok (by simpa using other)

/-- Two locations of one call that may both be the variable `y` whole, the
first passed `mut`, no part of a case and captured by no closure, are rejected. -/
theorem checkExclusive_same {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post) (mutable : l.conv = .mutable) (own : l.captured = false)
    {a b : Place} {y : Name} (inL : (a, some (y, [])) ∈ l.located)
    (inO : (b, some (y, [])) ∈ o.located) (whole : caseHolder? a = none) : False := by
  have apart := checkExclusive_apart ok split other mutable own _ inL _ inO
  simp [clashes, whole, shapesOverlap, stepRests, stepRests.go] at apart

/-- A variable `r` bound with `ref` to the variable `y`, passed `mut`, may
not be passed beside `y` itself, by any convention that passes `y` as a
location: both are located at `y`, whole (`passedPlace_refVar`,
`passedPlace_plainVar`). -/
theorem checkExclusive_refVar_origin {s out : State} {r y : Name} {c : Conv}
    {pre post : List PassedLoc}
    (other : { conv := c, place := .var y, places := [.var y], shapes := [some (y, [])] } ∈ pre ++ post) :
    (checkExclusive (pre ++
      { conv := .mutable, place := .var r, places := [.var y], shapes := [some (y, [])] } ::
        post)).run s ≠ .ok ((), out) :=
  fun ok => checkExclusive_same ok rfl other rfl rfl (a := .var y) (y := y) (b := .var y)
    (by simp [PassedLoc.located]) (by simp [PassedLoc.located]) rfl

end MojoGrimoire.Check.RefFacts
