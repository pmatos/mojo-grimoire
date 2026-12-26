import MojoGrimoireProofs.Soundness.ScalarSimple
import MojoGrimoireProofs.Soundness.RefPush

/-!
A `ref r = y` binding of the fragment binds a fresh name of the
function's references to a variable `y`, no list variable and no struct
parameter, that is in scope: a scalar local or parameter, or a reference
bound earlier. The checker adds `r` as a reference whose origin is the
variable that `y` resolves to, and the run binds it there. Neither
changes a cell, and the frame keeps its shape.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check ScalarCheck ScalarStmtCheck
open MojoGrimoire.Check.RefFacts MojoGrimoire.Check.TypeCleanup MojoGrimoire.Check.CallInput
  MojoGrimoire.Check.RootCleanup

/-- A variable of the frame that no list variable and no struct parameter
names has type `Int` or `Bool`, whether or not it is a reference. -/
theorem LocalVars.scalarTy {L R : List Name} {P : List (Name × Ty)} {vars : List VarState}
    (h : LocalVars L R P vars) {v : VarState} (mem : v ∈ vars) (out : v.name ∉ L)
    (notP : P.lookup v.name = none) : v.ty = .int ∨ v.ty = .bool := by
  rcases h v mem with ⟨-, -, ⟨-, ⟨-, ty⟩ | ⟨inL, -⟩⟩ | ⟨named, -⟩⟩ | ⟨-, -, -, ty, -⟩
  · exact ty
  · exact absurd inL out
  · rw [notP] at named
    cases named
  · exact ty

/-- The parts that a reference to the variable `y` may point into: those of
`y` when it is a reference, and else the whole of `y`. -/
theorem refShapes_var {prog : Program} {s : Check.State} {y : Name} {w : VarState}
    (found : s.vars.find? (·.name == y) = some w) :
    (refShapes prog (.place (.var y))).run s =
      .ok (match w.access with | .alias _ ss _ _ => ss | _ => [(y, [])], s) := by
  have places : (originPlaces prog (.place (.var y))).run s = .ok ([.var y], s) := rfl
  have get : (MonadState.get : CheckM Check.State).run s = .ok (s, s) := rfl
  have shapes : (placeShapesOr prog (.var y)).run s =
      .ok (match w.access with | .alias _ ss _ _ => ss | _ => [(y, [])], s) := by
    have inner : (placeShapes prog (.var y)).run s =
        .ok (match w.access with | .alias _ ss _ _ => ss | _ => [(y, [])], s) := by
      unfold placeShapes
      simp only [shapeOf, pure_bind, splitPlace]
      rw [bindOk _ get, found]
      obtain ⟨n, t, a, _, _, _, _, _⟩ := w
      cases a <;> simp <;> rfl
    unfold placeShapesOr
    exact Check.TypeCleanup.catch_ok inner
  unfold refShapes
  dsimp only
  rw [bindOk _ places]
  have noLoop : Check.loopedOver? (.var y) = none := rfl
  simp only [noLoop, pure_bind, List.forIn_cons, List.forIn_nil, bind_assoc]
  rw [bindOk _ shapes]
  rfl

/-- A `ref` binding to a variable whose binding may point into no
temporary, that the checker accepts, binds a fresh name: the variable is
in scope, and the binding adds one variable of its type, a reference
whose origins are the places that the variable may be, which may point
into no temporary and may be changed through exactly when the variable
may, and changes nothing else. -/
theorem refVar_check {prog : Program} {sig : FunDecl} {s out : Check.State} {x y : Name}
    (shaped : ∀ w, s.vars.find? (·.name == y) = some w →
      VarShape w.access ∧ isView w.ty = false ∧ iteratesViews w.ty = false)
    (ok : (checkSimple prog sig (.refDecl x (.place (.var y)))).run s = .ok ((), out)) :
    ∃ w, s.vars.find? (·.name == y) = some w ∧ s.vars.any (·.name == x) = false ∧
      out = {s with vars := ⟨x, w.ty, .alias (resolvePlace s.vars (.var y))
        (match w.access with | .alias _ ss _ _ => ss | _ => [(y, [])]) (canChangeIn s.vars (.var y)) false,
        [], [], [], [], []⟩ :: s.vars} := by
  obtain ⟨mid, t, ss, tmp, fresh, checked, read, temp, shapes, rfl⟩ := Check.RefFacts.refPlace_shapes rfl (by unfold startVisit; split <;> rfl) ok
  rw [Check.checkIndices_var] at checked
  cases checked
  cases found : s.vars.find? (·.name == y) with
  | none =>
    obtain ⟨_, _, ty, _⟩ := bind_ok read
    rw [Check.placeTy_var] at ty
    obtain ⟨_, _, look, _⟩ := bind_ok ty
    unfold lookup at look
    have find : (findVar y).run s = .ok (s.vars.find? (·.name == y), s) := rfl
    rw [bindOk _ find, found] at look
    cases look
  | some w =>
    obtain ⟨t', mid, ty, rest⟩ := bind_ok read
    rw [typeOf_var found] at ty
    cases ty
    obtain ⟨v, mid, look, rest⟩ := bind_ok rest
    simp only [splitPlace] at look
    rw [lookup_found found] at look
    cases look
    have ty : t = w.ty := by
      split at rest
      · obtain ⟨st, mid, -, rest⟩ := bind_ok rest
        split at rest
        · obtain ⟨_, _, _, rest⟩ := bind_ok rest
          exact (congrArg (·.1) (Except.ok.inj rest)).symm
        · exact (congrArg (·.1) (Except.ok.inj rest)).symm
      · exact (congrArg (·.1) (Except.ok.inj rest)).symm
    subst ty
    obtain ⟨shape, noView, noWalk⟩ := shaped w found
    have through : (throughTemp (.var y)).run s = .ok (false, s) := by
      have run : (throughTemp (.var y)).run s =
          .ok ((s.vars.find? (·.name == y)).any (·.access matches .alias _ _ _ true), s) := rfl
      rw [run, found]
      rcases shape with (h | h | h) | ⟨z, ss, m, h⟩ <;> simp [h]
    have none : tmp = false := by
      simp only [tempOrigin] at temp
      rw [bindOk _ through] at temp
      exact (congrArg (·.1) (Except.ok.inj temp)).symm
    subst none
    rw [refShapes_var found] at shapes
    cases shapes noView noWalk
    have change : refAccess s.vars (.var y) Access.canChange = canChangeIn s.vars (.var y) := by
      simp only [refAccess, canChangeIn, splitPlace, found, Option.any_some, mutableBinding, ite_true]
      rcases shape with (h | h | h) | ⟨z, ss, m, h⟩ <;> simp [h, Access.canChange] <;>
        first | rfl | (intro never; change false = true at never; cases never)
    exact ⟨w, rfl, fresh, by rw [change, show patternPart (.place (.var y)) = false from rfl, Bool.not_false, Bool.and_true]⟩

/-- An accepted `ref` binding of the fragment, to a variable that is no
list variable and no struct parameter, runs in its frame, binding a fresh
reference in front of it, writes no variable, and keeps the frame of the
function's variables, the phase and which checks are on. -/
theorem checkedRefDeclStmt {L R : List Name} {P : List (Name × Ty)} {prog : Program} {sig : FunDecl}
    {res : Ty} {s s' : Check.State} {x y : Name} (locals : ScalarVars L R P s.vars)
    (ordinary : isTempName x = false) (named : x ∈ R) (out : x ∉ L) (notP : P.lookup x = none)
    (outY : y ∉ L) (notPY : P.lookup y = none)
    (ok : (checkSimple prog sig (.refDecl x (.place (.var y)))).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.refDecl x (.place (.var y))) s s' := by
  obtain ⟨w, found, fresh, rfl⟩ := refVar_check (fun w found => by
    have mem := List.mem_of_find?_eq_some found
    have nameY : w.name = y := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == y) found)
    refine ⟨locals.access.shape mem, ?_⟩
    rcases locals.access.scalarTy mem (nameY ▸ outY) (nameY ▸ notPY) with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩) ok
  have mem := List.mem_of_find?_eq_some found
  have nameY : w.name = y := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == y) found)
  have shape := locals.access.shape mem
  obtain ⟨z, resolved⟩ := VarShape.resolve found shape
  have freshAll : ∀ u ∈ s.vars, u.name ≠ x := fun u hu eq => by
    have := List.any_eq_false.mp fresh u hu
    simp [eq] at this
  refine ⟨fun strict => ?_, fun _ => BlockChanges.declare _ _, locals.cons freshAll ordinary ?_,
    by simp [falls], rfl, rfl⟩
  · change RunsStmt prog res s.vars _ s.live _
    rw [strict.1]
    exact RunsStmt.refVar (w := w) rfl rfl (List.find?_eq_none.mpr fun u hu eq => freshAll u hu (eq_of_beq eq)) found
      shape rfl rfl
  · intro v hv
    rcases List.mem_singleton.mp hv with rfl
    refine .inr ⟨named, out, notP, locals.access.scalarTy (v := w) mem (nameY ▸ outY) (nameY ▸ notPY), z, _, _, by rw [resolved], ?_⟩
    rcases locals.access w mem with ⟨plain, -⟩ | ⟨-, -, -, -, z', ss, m, alias, whole⟩
    · have same : resolvePlace s.vars (.var y) = [.var y] :=
        Check.RefFacts.resolvePlace_plain fun u seen => by
          simp only [splitPlace] at seen
          rw [found] at seen
          cases seen
          rcases plain with h | h | h <;> rw [h] <;> simp
      rw [same] at resolved
      cases resolved
      rcases plain with h | h | h <;> rw [h]
    · rw [Check.RefFacts.resolvePlace_alias (by simpa [splitPlace] using found) alias] at resolved
      cases resolved
      rw [alias]
      exact whole

end MojoGrimoire.Soundness
