import MojoGrimoire.Check.ElaborationTypeFields

/-!
Type and unreachable-state validation of operation cleanup. An explicit copy of a root or a chain of fields receives the last-use releases selected by the real ownership transformation.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem wrapped_operation (p : Program) (s mid : State) (e : Expr) (asRef : Bool) (replacement : Option Place)
    (pre early post : List Place) (t : Ty) (plain : ∀ op a b, e ≠ .binary op a b)
    (entry : pre = [] ∨ noCall e = true) (value : (checkExprAs p asRef e false replacement).run s = .ok (t,mid))
    (silent : Silent mid) (phase : mid.phase ≠ .inst) (eligible : ∀ q ∈ pre ++ (early ++ post), Legal p mid q) :
    ∃ out, Extends mid out ∧ Extends out mid ∧ out = {mid with vars := out.vars} ∧
      (checkExprAs p asRef (withDropsOf e pre early post) false replacement).run s = .ok (t,out) := by
  by_cases empty : (pre.isEmpty && early.isEmpty && post.isEmpty) = true
  · simp only [Bool.and_eq_true,List.isEmpty_iff] at empty
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := empty
    exact ⟨mid,Extends.refl mid,Extends.refl mid,rfl,value⟩
  obtain ⟨start,first,firstBack,startShape,opened⟩ := end_schedule p mid pre .noneType none silent phase
    (fun q h => eligible q (List.mem_append_left _ h))
  obtain ⟨out,last,lastBack,outShape,closed⟩ := end_schedule p start (early ++ post) t none
    (by rw [startShape]; exact silent) (by rw [startShape]; exact phase)
    (fun q h => (eligible q (List.mem_append_right _ h)).extends first)
  have entered : (checkPreCall p e pre replacement).run mid = .ok ((),start) := by
    rw [pre_noCall p e pre replacement entry,bind_value opened]; rfl
  refine ⟨out,first.trans last,lastBack.trans firstBack,?_,?_⟩
  · exact outShape.trans (congrArg (fun st => {st with vars := out.vars}) startShape)
  · simp only [withDropsOf,ite_eq_right empty]
    rw [checkExprAs.eq_22]
    · simp only [checkCleanup,Bool.false_and,Bool.false_eq_true,ite_false,StateT.run_bind,value]
      change (do checkPreCall p e pre replacement; endDrops p (early ++ post) t).run mid = _
      rw [bind_value entered]; exact closed
    · exact plain

theorem scheduled (ctx : Ctx) (top : Bool) (src e : Expr) (used pre post inner moved : List Place)
    (s mid : State) (asRef : Bool) (replacement : Option Place) (t : Ty) (plain : ∀ op a b, e ≠ .binary op a b)
    (entry : pre = [] ∨ noCall e = true) (value : (checkExprAs ctx.prog asRef e false replacement).run s = .ok (t,mid))
    (silent : Silent mid) (phase : mid.phase ≠ .inst) (eligible : ∀ q ∈ pre ++ post, Legal ctx.prog mid q) :
    ∃ out, Extends mid out ∧ Extends out mid ∧ out = {mid with vars := out.vars} ∧
      (checkExprAs ctx.prog asRef (Elaborated.opAt ctx top src e used pre post inner moved).out false replacement).run s = .ok (t,out) := by
  let ds := if top then diff post (locSlots ctx.prog ctx.sl ctx.env src) else post
  let early := (splitPost ctx ds).1
  let later := if top then (splitPost ctx ds).2.filter (tempsIn e).contains else (splitPost ctx ds).2
  have sub : ∀ q ∈ ds, q ∈ post := by
    intro q h; cases top <;> first | exact h | exact (List.mem_filter.mp h).1
  have selected : ∀ q ∈ early ++ later, q ∈ post := by
    intro q h; apply sub
    rcases List.mem_append.mp h with left | right
    · unfold early splitPost at left
      rw [List.partition_eq_filter_filter] at left
      exact (List.mem_filter.mp left).1
    · unfold later splitPost at right
      rw [List.partition_eq_filter_filter] at right
      cases top with
      | false => exact (List.mem_filter.mp right).1
      | true => exact (List.mem_filter.mp (List.mem_filter.mp right).1).1
  apply wrapped_operation ctx.prog s mid e asRef replacement pre early later t plain entry value silent phase
  intro q h
  rcases List.mem_append.mp h with a | b
  · exact eligible q (List.mem_append_left _ a)
  · exact eligible q (List.mem_append_right _ (selected q b))

theorem selected_owner (owned : List Place) (direct : List (List Place × Bool)) (after : List Place) (q : Place)
    (h : q ∈ (opDrops owned direct after).1 ++ (opDrops owned direct after).2.1) : q ∈ owned := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  rcases List.mem_append.mp h with a | b
  · have h := (List.mem_filter.mp a).2
    simp only [Bool.and_eq_true,List.contains_iff_mem] at h
    exact h.1
  · exact (List.mem_filter.mp b).1

/-- The actual last-use transformation of the explicit copy of any field path
is accepted in a type or unreachable state once the source copy was accepted
in a scope with the same visible declarations. The selected storage may be a
whole root or a destructor's individual field. -/
theorem copy_fields (ctx : Ctx) (s lowered mid : State) (x : Name) (path : Path) (t : Ty)
    (asRef top : Bool) (after : List Place) (replacement : Option Place)
    (scope : Extends s lowered) (silent : Silent lowered) (phase : lowered.phase ≠ .inst)
    (owners : ∀ q ∈ ctx.owned, Legal ctx.prog lowered q)
    (source : (checkExprAs ctx.prog asRef (.copy (partPlace x path)) false replacement).run s = .ok (t,mid)) :
    ∃ out, Extends lowered out ∧ Extends out lowered ∧ out = {lowered with vars := out.vars} ∧
      (checkExprAs ctx.prog asRef (elabExpr ctx top (.copy (partPlace x path)) after).out false replacement).run lowered = .ok (t,out) := by
  rw [elabExpr,field_elab ctx _ _ false (field_path x path)]
  apply scheduled _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by intro op a b eq; cases eq) (Or.inr rfl)
    (copy_read ctx.prog s lowered mid x path t asRef replacement scope silent source) silent phase
  intro q h; exact owners q (selected_owner _ _ _ q h)

end MojoGrimoire.Check.TypeCleanup
