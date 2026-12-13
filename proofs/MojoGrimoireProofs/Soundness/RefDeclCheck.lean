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

/-- A `ref` binding to a variable whose binding may point into no
temporary, that the checker accepts, binds a fresh name: the variable is
in scope, and the binding adds one variable of its type, a reference
whose origins are the places that the variable may be, which may point
into no temporary, and changes nothing else. -/
theorem refVar_check {prog : Program} {sig : FunDecl} {s out : Check.State} {x y : Name}
    (notTemp : ∀ w, s.vars.find? (·.name == y) = some w → ∀ os m sub, w.access ≠ .alias os m sub true)
    (ok : (checkSimple prog sig (.refDecl x (.place (.var y)))).run s = .ok ((), out)) :
    ∃ w m sub, s.vars.find? (·.name == y) = some w ∧ s.vars.any (·.name == x) = false ∧
      out = {s with vars := ⟨x, w.ty, .alias (resolvePlace s.vars (.var y)) m sub false,
        [], [], [], [], []⟩ :: s.vars} := by
  obtain ⟨mid, t, m, sub, tmp, fresh, checked, read, temp, rfl⟩ := Check.RefFacts.refPlace_ok ok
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
    have run : (tempOrigin prog true (.place (.var y))).run s =
        .ok (((s.vars.find? (·.name == y)).any (·.access matches .alias _ _ _ true)) || false, s) := rfl
    rw [run, found] at temp
    have never := notTemp w found
    have none : tmp = false := by
      cases temp
      simp only [Option.any_some, Bool.or_false]
    subst none
    exact ⟨w, m, sub, rfl, fresh, rfl⟩

/-- An accepted `ref` binding to a variable gives a reference that may be
changed through exactly when the variable may. -/
theorem refVar_mutable {prog : Program} {sig : FunDecl} {s out : Check.State} {x y : Name}
    (ok : (checkSimple prog sig (.refDecl x (.place (.var y)))).run s = .ok ((), out)) :
    ∃ t os sub tmp, out.vars.head? =
      some ⟨x, t, .alias os (canChangeIn s.vars (.var y)) sub tmp, [], [], [], [], []⟩ := by
  have get (st : Check.State) : (MonadState.get : CheckM Check.State).run st = .ok (st, st) := rfl
  unfold checkSimple at ok
  rw [bind_value (get s)] at ok
  cases fresh : s.vars.any (·.name == x) with
  | true =>
    simp only [fresh, ite_true] at ok
    obtain ⟨_, _, never, -⟩ := bind_success ok
    exact absurd never (typedFirst_throw _ _ _ _ _)
  | false =>
    simp only [fresh, Bool.false_eq_true, ite_false] at ok
    obtain ⟨⟨t, os, m⟩, mid, target, ok⟩ := bind_success ok
    unfold refTarget at target
    obtain ⟨int, st, probe, target⟩ := bind_success target
    have same : st = s := readonly_try ((shape_readonly prog (.var y)).bind fun _ => Preserves.pure _)
      (fun _ => Preserves.pure _) s st int probe
    subst st
    cases int with
    | true =>
      simp only [ite_true] at target
      obtain ⟨_, _, _, target⟩ := bind_success target
      obtain ⟨_, _, never, _⟩ := bind_success target
      cases never
    | false =>
      simp only [Bool.false_eq_true, ite_false] at target
      obtain ⟨_, mid1, indices, target⟩ := bind_success target
      rw [Check.checkIndices_var] at indices
      cases indices
      obtain ⟨_, mid2, base, target⟩ := bind_success target
      cases base
      obtain ⟨ty, mid3, loc, target⟩ := bind_success target
      have same : mid3 = s := locate_readonly prog (.var y) s mid3 ty loc
      subst mid3
      unfold refOfPlace at target
      simp only [StateT.run] at target
      split at target
      · cases target
      · cases target
        obtain ⟨sub, mid', subs, rest⟩ := bind_success ok
        change Except.ok (ε := CheckError) (_, s) = _ at subs
        cases subs
        obtain ⟨tmp, mid2, temp, last⟩ := bind_success rest
        have same : mid2 = s := tempOrigin_place prog _ s mid2 tmp temp
        subst mid2
        cases last
        exact ⟨_, _, _, _, rfl⟩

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
  obtain ⟨t, os, sub0, tmp, head⟩ := refVar_mutable ok
  obtain ⟨w, m, sub, found, fresh, rfl⟩ := refVar_check (fun w found =>
    (locals.access.shape (List.mem_of_find?_eq_some found)).notTemp) ok
  simp only [List.head?_cons, Option.some.injEq, VarState.mk.injEq, Access.alias.injEq] at head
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
      shape rfl head.2.2.1.2.1
  · intro v hv
    rcases List.mem_singleton.mp hv with rfl
    refine .inr ⟨named, out, notP, locals.access.scalarTy (v := w) mem (nameY ▸ outY) (nameY ▸ notPY), z, m, sub, ?_⟩
    simp only [resolved]

end MojoGrimoire.Soundness
