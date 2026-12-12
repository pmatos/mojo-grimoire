import MojoGrimoire.Check.ElaborationDropPlaces

/-!
The steps of `TypeCleanup.DropBelow` for the leaves of an expression that
the second pass never wraps: integer, Boolean and string literals, a place, a transfer and a filled
hidden cell. Each keeps its form around a wrapping of its place or value
(`Wraps`), so the wrapped check runs the same checks on the wrapped place
or value. A hidden cell that the source check fills is visible, owned and
of the value's type, so it is in the explicit state too, and filling it
there keeps the shape (`fill_cell`).
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput
  StoragePreservation

theorem int_step (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (k : Int)
    {s lowered : State} (same : Same s lowered) :
    Tracks Eq (checkExprAs p asRef (.int k) late target scalarArg) (checkExprAs p asRef (.int k) late target scalarArg)
      s lowered := by
  simp only [checkExprAs]; exact Tracks.pure same rfl

theorem bool_step (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (b : Bool)
    {s lowered : State} (same : Same s lowered) :
    Tracks Eq (checkExprAs p asRef (.bool b) late target scalarArg) (checkExprAs p asRef (.bool b) late target scalarArg)
      s lowered := by
  simp only [checkExprAs]; exact Tracks.pure same rfl

theorem str_step (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (t : String)
    {s lowered : State} :
    Tracks Eq (checkExprAs p asRef (.str t) late target scalarArg) (checkExprAs p asRef (.str t) late target scalarArg)
      s lowered := by
  simp only [checkExprAs]; exact tracks_throw _ _

theorem place_step (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (q q' : Place)
    (w : WrapsPlace q q') {s lowered : State} (st : Start p s lowered (releasesIn (.place q')))
    (h : DropBelow p (5 * sizeOf (Expr.place q))) :
    Tracks Eq (checkExprAs p asRef (.place q) late target scalarArg)
      (checkExprAs p asRef (.place q') late target scalarArg) s lowered := by
  simp only [checkExprAs]
  refine (h.checkIndices q q' s lowered (by drop_bound) w st).bind fun _ _ mid out _ same frame _ => ?_
  exact tracks_use p asRef same (frame.silent st.quiet) w.strip

theorem transfer_step (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (q q' : Place)
    (w : WrapsPlace q q') {s lowered : State} (st : Start p s lowered (releasesIn (.transfer q')))
    (h : DropBelow p (5 * sizeOf (Expr.transfer q))) :
    Tracks Eq (checkExprAs p asRef (.transfer q) late target scalarArg)
      (checkExprAs p asRef (.transfer q') late target scalarArg) s lowered := by
  simp only [checkExprAs]
  refine (h.requireOwnOrigin q q' s lowered (by drop_bound) w st).bind fun _ _ mid out _ same frame _ => ?_
  refine (h.checkIndices q q' mid out (by drop_bound) w (st.next same frame fun r m => m)).bind
    fun _ _ mid1 out1 _ same1 frame1 _ => ?_
  exact tracks_transfer p same1 ((frame.trans frame1).silent st.quiet) w.strip

/-- Filling a hidden cell, in two quiet states of the same shape: the
source fill finds the cell visible, owned and of the value's type, and so
does the explicit one. -/
theorem follows_checkTemp {s lowered : State} (same : Same s lowered) (quiet : Silent lowered) (x : Name) (t : Ty) :
    Follows Eq (checkTemp x t) (checkTemp x t) s lowered := by
  apply Follows.keeps same
  intro u mid run
  have whole := run
  unfold checkTemp at run
  obtain ⟨v,u1,look,rest1⟩ := bind_success run
  obtain ⟨seen,e1⟩ := lookup_source x s u1 v look
  subst u1
  by_cases flag : (isTempName x && v.access == .owned) = true
  · have hidden : isTempName x = true ∧ v.access = .owned := by
      have parts := (Bool.and_eq_true _ _).mp flag
      refine ⟨parts.1,?_⟩
      have h2 := parts.2
      revert h2; cases v.access <;> intro h2 <;> first | rfl | cases h2
    simp only [flag,ite_true] at rest1
    obtain ⟨_,u3,typed,_⟩ := bind_success rest1
    have ty : v.ty = t ∨ fnConverts t v.ty = true := by
      unfold expect at typed
      split at typed
      · rename_i eq; simpa using eq
      · cases typed
    obtain ⟨w,look',ty',access'⟩ := same.fwd x v seen
    obtain ⟨src,srcSame,srcRun⟩ := fill_cell s x v t seen hidden.1 hidden.2 ty (same.symm.frame.silent quiet)
    rw [srcRun] at whole
    cases whole
    obtain ⟨out,lowSame,lowRun⟩ := fill_cell lowered x w t look' hidden.1 (access'.trans hidden.2) (ty' ▸ ty) quiet
    exact ⟨srcSame,out,lowSame,lowRun⟩
  · simp only [flag,Bool.false_eq_true,ite_false] at rest1
    obtain ⟨_,_,thrown,_⟩ := bind_success rest1
    cases thrown

theorem tracks_checkTemp {s lowered : State} (same : Same s lowered) (quiet : Silent lowered) (x : Name) (t : Ty) :
    Tracks Eq (checkTemp x t) (checkTemp x t) s lowered :=
  ⟨follows_checkTemp same quiet x t,Fails.back (follows_checkTemp same.symm (same.symm.frame.silent quiet) x t)⟩

/-- Whether an expression is a literal of one `Int`. -/
def scalarLit : Expr → Bool
  | .list .int [_] => true
  | _ => false

/-- The value of a hidden cell is a literal of one `Int` exactly when a
wrapping of it is. -/
theorem scalar_wraps {v v' : Expr} (w : Wraps v v') : scalarLit v = scalarLit v' := by
  cases w with
  | intList ws => cases ws with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl
  | @list t es es' pre early post ne _ =>
    have plain : ∀ xs, scalarLit (.list t xs) = false := fun xs => by
      cases t <;> first | rfl | simp at ne
    unfold withDropsOf; split
    · rw [plain,plain]
    · rw [plain]; rfl
  | copy _ | call _ | method _ _ | unary _ _ | arith _ _ _ _ | logic _ _ _ | listInit _ =>
    unfold withDropsOf; split <;> rfl
  | int _ | bool _ | str _ | place _ | transfer _ | temp _ | funRef _ => rfl
  | callValue _ _ =>
    unfold withDropsOf; split <;> rfl

theorem cell_step (p : Program) (asRef late : Bool) (target : Option Place) (scalarArg : Bool) (x : Name)
    (v v' : Expr) (w : Wraps v v') {s lowered : State} (st : Start p s lowered (releasesIn (.temp x v')))
    (h : DropBelow p (5 * sizeOf (Expr.temp x v))) :
    Tracks Eq (checkExprAs p asRef (.temp x v) late target scalarArg)
      (checkExprAs p asRef (.temp x v') late target scalarArg) s lowered := by
  have fill : ∀ sa, Tracks Eq (do checkTemp x (← checkExprAs p asRef v false none sa))
      (do checkTemp x (← checkExprAs p asRef v' false none sa)) s lowered := fun sa =>
    (h.expr asRef v v' false none sa s lowered (by drop_bound) w st).bind fun t t' mid out eqt same frame _ => by
      subst eqt
      exact tracks_checkTemp same (frame.silent st.quiet) x t
  by_cases lit : ∃ a, v = .list .int [a]
  · obtain ⟨a,rfl⟩ := lit
    cases w with
    | intList ws =>
      cases ws with
      | cons wa rest =>
        cases rest
        rw [checkExprAs.eq_23,checkExprAs.eq_23]
        apply Tracks.ite
        · intro _
          exact h.expr asRef _ _ false none true s lowered (by drop_bound) (.intList (.cons wa .nil)) st
        · intro _; exact fill false
    | list ne _ => simp at ne
  · have lit' : ∀ a, v' ≠ .list .int [a] := by
      intro a eq
      have := scalar_wraps w
      rw [eq] at this
      cases v <;> simp_all [scalarLit]
    rw [checkExprAs.eq_24 _ _ _ _ _ _ _ (fun a e => lit ⟨a,e⟩),checkExprAs.eq_24 _ _ _ _ _ _ _ lit']
    simp only [Bool.and_false,Bool.false_eq_true,ite_false]
    exact fill false

end MojoGrimoire.Check.TypeCleanup
