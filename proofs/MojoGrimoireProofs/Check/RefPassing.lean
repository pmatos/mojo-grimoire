import MojoGrimoireProofs.Check.ChangeRecords
import MojoGrimoireProofs.Check.RefWrites
import MojoGrimoireProofs.Check.ArgCases

/-!
What the checker requires of a variable `r` bound with `ref` to a variable
`y` that is passed `mut` to a call. The argument is accepted only when the
reference may be changed through and, where the checker validates
ownership, when `r` is still valid and `y` is initialized
(`checkArg_refMut`). `r` is passed as the location `y`, whole
(`passedPlace_refVar`), so the check of exclusivity compares it with the
other locations of the call as `y`. A location passed `mut` that the check
accepts clashes with no other (`checkExclusive_apart`), so the check
rejects the locations of `two(x, r)`, with `r` bound to `x`
(`checkExclusive_refVar_origin`), as it rejects any two locations that may
both be `x` whole, one of them passed `mut` (`checkExclusive_same`). A call
records a change of each place passed `mut`
(`changedArgs_cons_mutable_place`), and a change of `r` is recorded on `y`
(`changePlace_refVar`).

These are facts about the parts of a call. The proof of references to
`Int` and `Bool` (`RefFunctions`, the feature PR of step 2 of #37)
composes them over the whole call. They admit no new program.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- A match that is put off and succeeds gives what it gives at once. -/
theorem deferMatch?_ok {α : Type} {rest : Option (CheckError → CheckM Unit)} {typing : CheckM Unit} {x : CheckM α}
    {s out : State} {a : α} (ok : (deferMatch? rest typing x).run s = .ok (a, out)) : x.run s = .ok (a, out) := by
  cases rest with
  | none => exact ok
  | some rest =>
    change Except.tryCatch (x.run s) _ = _ at ok
    cases h : x.run s with
    | ok r => rw [h] at ok; exact ok
    | error err =>
      rw [h] at ok
      obtain ⟨_, _, _, bad⟩ := bind_success ok
      cases bad

/-- Matching a value bound to a parameter changes nothing. -/
theorem expectBound_readonly (prog : Program) (fit : Fit) (t u : Ty) : ReadOnly (expectBound prog fit t u) := by
  unfold expectBound
  split
  · exact Preserves.pure _
  · split
    · intro s t a bad; contradiction
    · exact readonly_expect fit t u

/-- An accepted argument `r` passed `mut`, where `r` is bound with `ref`
to the variable `y`. -/
theorem checkArg_refMut {prog : Program} {fit : Fit} {callee n : Name} {t : Ty} {load : ArgLoad}
    {rest : Option (CheckError → CheckM Unit)} {s out : State} {r y : Name} {v : VarState} {ss : List Shape} {m tmp : Bool} {res : List Place × Nat}
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] ss m tmp)
    (plain : holdsPointer t = false) (noStruct : ∀ u, t ≠ .struct u)
    (ok : (checkArg prog fit callee ⟨.mutable, n, t⟩ load (.place (.var r)) rest).run s = .ok (res, out)) :
    m = true ∧ out = s ∧ res = ([.var r], s.changes.length) ∧
      (s.live = true → s.phase = .flow →
        s.stale.contains r = false ∧
        ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true) := by
  rw [checkArg_place, var_indices prog r, pure_bind] at ok
  replace ok := deferMatch?_ok ok
  rw [passPlaceArg_bound _ _ _ _ _ rfl, intElemBool_var] at ok
  simp only [pure_bind, Bool.false_eq_true, ite_false] at ok
  obtain ⟨_, s2, pass, ok⟩ := bind_success ok
  rw [passPlace_mutable] at pass
  replace pass := readPassed_ok (fun u s r h ok => by
    obtain ⟨_, _, _, fits⟩ := bind_success ok
    exact expectBound_pointer h plain noStruct _ _ fits) pass
  obtain ⟨ty, s3, read, pass⟩ := bind_success pass
  have same : s3 = s := read_readonly prog (.var r) s s3 ty read
  rw [same] at pass
  obtain ⟨_, s4, req, fits⟩ := bind_success pass
  have direct (lane : CheckM Unit) : (requireMutableArg prog (.var r) fit lane).run s =
      (do lane; requireMutable (.var r) fit : CheckM Unit).run s := by
    unfold requireMutableArg
    rfl
  rw [direct] at req
  obtain ⟨_, s5, lane, req⟩ := bind_success req
  cases lane
  rw [requireMutable_alias fit found access] at req
  cases m with
  | false => cases req
  | true =>
    cases req
    have kept : s2 = s := expectBound_readonly prog fit t ty s s2 _ fits
    rw [kept] at ok
    cases ok
    exact ⟨rfl, rfl, rfl, readAlias_refVar read found access⟩

/-- A parameter that takes no view is passed at its own convention. -/
theorem viewConv_plain {prm : Param} (noView : isView prm.ty = false) (changes : Bool) :
    viewConv prm changes = prm.conv := by
  unfold viewConv
  split
  · next h => rw [h] at noView; cases noView
  · rfl

theorem viewMisfit_plain {prm : Param} (noView : isView prm.ty = false) (changes : Bool) :
    viewMisfit prm changes = none := by
  unfold viewMisfit
  split
  · next h => rw [h] at noView; cases noView
  · rfl

/-- Where a place passed to a call is says nothing yet of a view that does
not fit. -/
theorem passedPlace_fits (prog : Program) (c : Conv) (p : Place) :
    (fun l : PassedLoc => ({ conv := l.conv, place := l.place, places := l.places, shapes := l.shapes } : PassedLoc)) <$>
      passedPlace prog c p = passedPlace prog c p := by
  unfold passedPlace
  simp only [map_bind]
  refine congrArg _ (funext fun s => ?_)
  split
  · simp only [map_bind]
    refine congrArg _ (funext fun shapes => ?_)
    split <;> simp
  · simp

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
    (args : List Expr) (noView : isView t = false) (plain : holdsPointer t = false) :
    locationArgs prog (⟨.mutable, n, t⟩ :: prms) (.place (.var x) :: args) = (do
      let rest ← locationArgs prog prms args
      pure ((← passedPlace prog .mutable (.var x)) :: rest)) := by
  rw [locationArgs_cons _ _ _ _ _ plain]
  have conv : viewConv ⟨.mutable, n, t⟩ false = .mutable := viewConv_plain noView false
  have fits : viewMisfit ⟨.mutable, n, t⟩ false = none := viewMisfit_plain noView false
  simp [passedByValue, intElemBool_var, noView, conv, fits]
  exact congrArg _ (funext fun rest => by
    conv => rhs; rw [← passedPlace_fits]
    rw [Functor.map_map])

/-- Where the exclusivity check accepts the locations of a call, a location
passed `mut` clashes with no other location of the call. -/
theorem checkExclusive_apart {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post) (mutable : l.conv = .mutable) :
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
        simp only [mutable, beq_self_eq_true, Bool.true_and, Bool.not_eq_true,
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
first passed `mut` and no part of a case, are rejected. -/
theorem checkExclusive_same {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post) (mutable : l.conv = .mutable)
    {a b : Place} {y : Name} (inL : (a, some (y, [])) ∈ l.located)
    (inO : (b, some (y, [])) ∈ o.located) (whole : caseHolder? a = none) : False := by
  have apart := checkExclusive_apart ok split other mutable _ inL _ inO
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
  fun ok => checkExclusive_same ok rfl other rfl (a := .var y) (y := y) (b := .var y)
    (by simp [PassedLoc.located]) (by simp [PassedLoc.located]) rfl

end MojoGrimoire.Check.RefFacts
