import MojoGrimoire.Check.RefWrites
import MojoGrimoire.Check.ArgCases

/-!
What the checker requires of a variable `r` bound with `ref` to a variable
`y` that is passed `mut` to a call. The argument is accepted only when the
reference may be changed through and, where the checker validates
ownership, when `r` is still valid and `y` is initialized
(`checkArg_refMut`). `r` is passed as the location `y`, whole
(`passedPlace_refVar`), so the check of exclusivity compares it with the
other locations of the call as `y`. A location passed `mut` that it
accepts clashes with no other (`checkExclusive_apart`), so `two(x, r)`,
with `r` bound to `x`, is rejected (`checkExclusive_refVar_origin`), as
any two locations that may both be `x` whole are (`checkExclusive_same`).
The call then records the change of `r` on `y`
(`changedArgs_cons_mutable_place`, `changePlace_refVar`).

The restated frame of step 2 of #37 (`37-2-frame`), and then the proof of
references to `Int` and `Bool` (`RefFunctions`, the feature PR of that
step), use these facts. They admit no new program.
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
  have kept : s4 = s := by
    unfold expectArg at fits
    split at fits
    · cases fits; rfl
    · cases fits
  rw [kept, requireMutable_alias fit found access] at req
  cases m with
  | false => cases req
  | true =>
    cases req
    cases ok
    refine ⟨rfl, rfl, rfl, fun live flow => ?_⟩
    have name : v.name = r := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == r) found)
    obtain ⟨stale, interior, origins⟩ := readAlias_ok read found access live flow
    rw [name] at stale interior
    obtain ⟨w, seen, init⟩ := origins (.var y) (.head _)
    exact ⟨stale, interior, w, seen, init⟩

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
  have find : (findVar r).run s = .ok (some v, s) := by
    change Except.ok (s.vars.find? (·.name == r), s) = _
    rw [found]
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
  have find : (findVar y).run s = .ok (some w, s) := by
    change Except.ok (s.vars.find? (·.name == y), s) = _
    rw [found]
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
first passed `mut` and not lent, are rejected. -/
theorem checkExclusive_same {locs : List PassedLoc} {s out : State}
    (ok : (checkExclusive locs).run s = .ok ((), out)) {pre post : List PassedLoc} {l o : PassedLoc}
    (split : locs = pre ++ l :: post) (other : o ∈ pre ++ post) (mutable : l.conv = .mutable)
    (lent : l.lent = false) {a b : Place} {y : Name} (inL : (a, some (y, [])) ∈ l.located)
    (inO : (b, some (y, [])) ∈ o.located) : False := by
  have apart := checkExclusive_apart ok split other mutable _ inL _ inO
  simp [lent, clashes, shapesOverlap] at apart

/-- A variable `r` bound with `ref` to the variable `y`, passed `mut`, may
not be passed beside `y` itself, by any convention that passes `y` as a
location: both are located at `y`, whole. -/
theorem checkExclusive_refVar_origin (prog : Program) (c : Conv) {s s' out : State} {r y : Name}
    {v w : VarState} {m sub tmp : Bool} (found : s.vars.find? (·.name == r) = some v)
    (access : v.access = .alias [.var y] m sub tmp) (foundY : s.vars.find? (·.name == y) = some w)
    (plain : ¬ w.access matches .alias ..) {lr ly : PassedLoc} {pre post : List PassedLoc}
    (passR : (passedPlace prog .mutable (.var r)).run s = .ok (lr, s))
    (passY : (passedPlace prog c (.var y)).run s = .ok (ly, s)) (other : ly ∈ pre ++ post) :
    (checkExclusive (pre ++ lr :: post)).run s' ≠ .ok ((), out) := by
  intro ok
  rw [passedPlace_refVar prog .mutable found access] at passR
  rw [passedPlace_plainVar prog c foundY plain] at passY
  cases passR
  cases passY
  exact checkExclusive_same ok rfl other rfl rfl (a := .var y) (y := y) (b := .var y)
    (by simp [PassedLoc.located]) (by simp [PassedLoc.located])

end MojoGrimoire.Check.RefFacts
