import MojoGrimoire.Check.RefWrites
import MojoGrimoire.Check.ArgCases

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

These are facts about the parts of a call. The restated frame of step 2 of
#37 (`37-2-frame`), and then the proof of references to `Int` and `Bool`
(`RefFunctions`, the feature PR of that step), compose them over the
whole call. They admit no new program.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- An accepted argument `r` passed `mut`, where `r` is bound with `ref`
to the variable `y`. -/
theorem checkArg_refMut {prog : Program} {fit : Fit} {callee n : Name} {t : Ty} {load : ArgLoad}
    {s out : State} {r y : Name} {v : VarState} {m sub tmp : Bool} {res : List Place × Nat}
    (found : s.vars.find? (·.name == r) = some v) (access : v.access = .alias [.var y] m sub tmp)
    (ok : (checkArg prog fit callee ⟨.mutable, n, t⟩ load (.place (.var r))).run s = .ok (res, out)) :
    m = true ∧ out = s ∧ res = ([.var r], s.changes.length) ∧
      (s.live = true → s.phase = .flow →
        s.stale.contains r = false ∧ s.interior.contains r = false ∧
        ∃ w, s.vars.find? (·.name == y) = some w ∧ initialized w.uninit [] = true) := by
  rw [checkArg_place, field_indices prog (.var r) (.root r), intElemBool_var] at ok
  have byRef : (Conv.mutable == Conv.mutable || Conv.mutable == Conv.ref) = true := rfl
  simp only [pure_bind, byRef, ite_true, Bool.false_eq_true, ite_false] at ok
  obtain ⟨_, s2, pass, ok⟩ := bind_success ok
  rw [passPlace_mutable] at pass
  obtain ⟨ty, s3, read, pass⟩ := bind_success pass
  have same : s3 = s := read_readonly prog (.var r) s s3 ty read
  rw [same] at pass
  obtain ⟨_, s4, fits, req⟩ := bind_success pass
  have kept : s4 = s := readonly_expect fit t ty s s4 _ fits
  rw [kept, requireMutable_alias fit found access] at req
  cases m with
  | false => cases req
  | true =>
    cases req
    cases ok
    exact ⟨rfl, rfl, rfl, readAlias_refVar read found access⟩

/-- A variable is located at its own shape, whole. -/
theorem placeShape_var (prog : Program) (x : Name) : placeShape prog (.var x) = pure (some (x, [])) := rfl

/-- A variable bound with `ref` to the variable `y`, passed as a location,
is passed as `y`, whole. -/
theorem passedPlace_refVar (prog : Program) (c : Conv) {s : State} {r y : Name} {v : VarState}
    {m sub tmp : Bool} (found : s.vars.find? (·.name == r) = some v)
    (access : v.access = .alias [.var y] m sub tmp) :
    (passedPlace prog c (.var r)).run s =
      .ok ({ conv := c, place := .var r, places := [.var y], shapes := [some (y, [])],
             lent := c == .ref && sub }, s) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  have find : (findVar r).run s = .ok (some v, s) := by rw [findVar_run, found]
  rw [passedPlace_eq, bind_value get, resolvePlace_refVar found access]
  simp only [List.mapM_cons, List.mapM_nil, placeShape_var, pure_bind, subscriptsMutable_eq,
    throughTransfer, Bool.false_eq_true, ite_false, mayChange_eq, bind_assoc, splitPlace]
  rw [bind_value find]
  simp [access, Access.subscriptsMutable, Access.asSubscripted, Access.canChange]
  rfl

/-- A variable that is no reference bound with `ref`, passed as a location,
is passed as itself, whole. -/
theorem passedPlace_plainVar (prog : Program) (c : Conv) {s : State} {y : Name} {w : VarState}
    (found : s.vars.find? (·.name == y) = some w) (plain : ¬ w.access matches .alias ..) :
    (passedPlace prog c (.var y)).run s =
      .ok ({ conv := c, place := .var y, places := [.var y], shapes := [some (y, [])],
             lent := c == .ref && w.access.subscriptsMutable }, s) := by
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  have find : (findVar y).run s = .ok (some w, s) := by rw [findVar_run, found]
  rw [passedPlace_eq, bind_value get,
    resolvePlace_plain fun u seen => by
      change s.vars.find? (·.name == y) = some u at seen
      rw [found] at seen; cases seen; exact plain]
  simp only [List.mapM_cons, List.mapM_nil, placeShape_var, pure_bind, subscriptsMutable_eq,
    throughTransfer, Bool.false_eq_true, ite_false, mayChange_eq, bind_assoc, splitPlace]
  rw [bind_value find]
  rfl

/-- A variable passed `mut` is passed as a location, the places it may be. -/
theorem locationArgs_mutVar (prog : Program) (n : Name) (t : Ty) (prms : List Param) (x : Name)
    (args : List Expr) :
    locationArgs prog (⟨.mutable, n, t⟩ :: prms) (.place (.var x) :: args) = (do
      let rest ← locationArgs prog prms args
      pure ((← passedPlace prog .mutable (.var x)) :: rest)) := by
  rw [locationArgs_cons]
  simp [passedByValue, intElemBool_var]

/-- Where the exclusivity check accepts the locations of a call, a location
passed `mut` clashes with no other location of the call. -/
theorem checkExclusive_apart {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post) (mutable : l.conv = .mutable) :
    ∀ a ∈ l.located, ∀ b ∈ o.located, clashes a.1 a.2 b.1 b.2 (l.lent && o.immutable) = false := by
  have go : ∀ (pre seen : List PassedLoc) (s : State),
      (checkExclusive.go (pre ++ l :: post) seen).run s = .ok ((), out) → o ∈ seen ++ pre ++ post →
      ∀ a ∈ l.located, ∀ b ∈ o.located, clashes a.1 a.2 b.1 b.2 (l.lent && o.immutable) = false := by
    intro pre
    induction pre with
    | nil =>
      intro seen s run mem a inL b inO
      simp only [List.nil_append, checkExclusive.go] at run
      split at run
      · obtain ⟨_, _, never, _⟩ := bind_success run
        cases never
      · rename_i fine
        simp only [mutable, beq_self_eq_true, Bool.true_or, Bool.true_and, Bool.not_eq_true,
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
  exact go pre [] s ok (by simpa using other)

/-- Two locations of one call that may both be the variable `y` whole, the
first passed `mut`, are rejected. -/
theorem checkExclusive_same {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post) (mutable : l.conv = .mutable)
    {a b : Place} {y : Name} (inL : (a, some (y, [])) ∈ l.located)
    (inO : (b, some (y, [])) ∈ o.located) : False := by
  have apart := checkExclusive_apart ok split other mutable _ inL _ inO
  simp [clashes, shapesOverlap, listOf] at apart

/-- A variable `r` bound with `ref` to the variable `y`, passed `mut`, may
not be passed beside `y` itself, by any convention that passes `y` as a
location: both are located at `y`, whole (`passedPlace_refVar`,
`passedPlace_plainVar`). -/
theorem checkExclusive_refVar_origin {s out : State} {r y : Name} {c : Conv} {sub lent : Bool}
    {pre post : List PassedLoc}
    (other : { conv := c, place := .var y, places := [.var y], shapes := [some (y, [])], lent } ∈ pre ++ post) :
    (checkExclusive (pre ++
      { conv := .mutable, place := .var r, places := [.var y], shapes := [some (y, [])], lent := Conv.mutable == Conv.ref && sub } ::
        post)).run s ≠ .ok ((), out) :=
  fun ok => checkExclusive_same ok rfl other rfl (a := .var y) (y := y) (b := .var y)
    (by simp [PassedLoc.located]) (by simp [PassedLoc.located])

end MojoGrimoire.Check.RefFacts
