import MojoGrimoire.Check.ElaborationTypeBinary

/-!
The check that a place passed to a `mut` or `ref` parameter, or assigned
in place, does not go through an element of an `Int`. That check reruns the
indices with every check on. In ordinary type checking it accepts, and
keeps the state, when the place has no such element or when the rerun
fails only in a later phase.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem indexed_shape (p : Program) (q : Place) (st : State) (sh : Shape)
    (h : (shapeOf p q).run st = .ok (sh,st)) : (intIndexed p q).run st = .ok (sh.2.contains .intElem,st) := by
  show tryCatch ((shapeOf p q >>= fun x => pure (x.2.contains .intElem)).run st) _ = _
  rw [StateT.run_bind,h]; rfl

theorem indexed_reads (p : Program) (q : Place) (s : State) : ∃ b, (intIndexed p q).run s = .ok (b,s) := by
  unfold intIndexed
  cases h : (shapeOf p q).run s with
  | error e =>
    refine ⟨false,?_⟩
    show tryCatch ((shapeOf p q >>= fun x => pure (x.2.contains .intElem)).run s) _ = _
    rw [StateT.run_bind,h]; rfl
  | ok pair =>
    obtain ⟨sh,out⟩ := pair
    have same : out = s := shape_readonly p q s out sh h
    subst same
    exact ⟨_,indexed_shape p q out sh h⟩

/-- A failing action under a handler runs the handler from the state
before the action. -/
theorem try_fails {α : Type} (x : CheckM α) (h : CheckError → CheckM α) (s : State) (e : CheckError)
    (fails : x.run s = .error e) : (tryCatch x h).run s = (h e).run s := by
  show tryCatch (x.run s) (fun e => (h e).run s) = _
  rw [fails]; rfl

/-- With every check on, the indices fail in a later phase, or give the
literal failure before instantiation (#822). Exclude an out-of-bounds
constant index into an `Int`, which has a separate rule. -/
def Excused (p : Program) (s : State) (check : CheckM Unit) : Prop :=
  ∃ e, check.run {s with allChecks := true} = .error e ∧
    (s.phase.rank < e.phase.rank ∨ (e = .noMatchingInit .int ∧ s.phase ≠ .inst)) ∧
    ∀ r i, e = .constantIndexOutOfBounds (.index r i) → ∃ t, (placeTy p r).run s = .ok (t,s) ∧ t ≠ .int

theorem elem_excused (p : Program) (q : Place) (check : CheckM Unit) (s : State)
    (ordinary : s.allChecks = false) (excused : Excused p s check) :
    (rejectIntElem p q check).run s = .ok ((),s) := by
  obtain ⟨b,indexed⟩ := indexed_reads p q s
  unfold rejectIntElem
  rw [StateT.run_bind,indexed]
  cases b
  · rfl
  · obtain ⟨e,fails,later,special⟩ := excused
    have getS : (get : CheckM State).run s = .ok (s,s) := rfl
    have raised : ((do modify fun x : State => {x with allChecks := true}; check; pure false) : CheckM Bool).run s =
        .error e := by
      have m : (modify fun x : State => {x with allChecks := true} : CheckM PUnit).run s =
        .ok ((),{s with allChecks := true}) := rfl
      rw [bind_value m,StateT.run_bind,fails]; rfl
    rw [ok_bind]
    dsimp only
    simp only [↓reduceIte]
    rw [bind_value getS,StateT.run_bind,try_fails _ _ s e raised]
    have passes : (if !s.allChecks && (s.phase.rank < e.phase.rank ||
        (e == .noMatchingInit .int && s.phase != .inst)) then pure true
        else throw e : CheckM Bool).run s = .ok (true,s) := by
      have deferred : (s.phase.rank < e.phase.rank ||
          (e == .noMatchingInit .int && s.phase != .inst)) = true := by
        rcases later with h | ⟨rfl, h⟩
        · simp [h]
        · cases phase : s.phase <;> first | rfl | exact absurd phase h
      simp only [ordinary, Bool.not_false, Bool.true_and, deferred, ite_true]; rfl
    split
    · rename_i r i
      obtain ⟨t,typed,other⟩ := special r i rfl
      rw [bind_value typed]
      have notInt : (t == Ty.int) = false := by simpa using other
      simp only [notInt,Bool.false_eq_true,ite_false]
      rw [passes]; rfl
    · rw [passes]; rfl

/-- For an excused failure the ordinary index check in `checkAssign` runs
from the original state. In particular any genuine type error of the
indices remains a type error, even in a body that is never called. -/
theorem binarySelf_excused (p : Program) (q : Place) (e : Expr) (s : State)
    (ordinary : s.allChecks = false) (excused : Excused p s (checkIndices p q)) :
    ((do rejectBinarySelf p q e; checkIndices p q) : CheckM Unit).run s =
      (checkIndices p q).run s := by
  have clear : (rejectBinarySelf p q e).run s = .ok ((), s) := by
    unfold rejectBinarySelf
    split
    · split
      · exact elem_excused p q _ s ordinary excused
      · rfl
    · rfl
  rw [bind_value clear]

/-- A place's shape depends only on the declared types of the visible
bindings. -/
theorem shape_extends (p : Program) (s out : State) (frame : Extends s out) :
    (q : Place) → (sh : Shape) → (shapeOf p q).run s = .ok (sh,s) → (shapeOf p q).run out = .ok (sh,out)
  | .var x, sh, h => by
    change Except.ok _ = _ at h
    cases h; rfl
  | .transferred a, sh, h => shape_extends p s out frame a sh h
  | .field a f, sh, h => by
    obtain ⟨inner,mid,first,rest⟩ := bind_success h
    have same : mid = s := shape_readonly p a s mid inner first
    subst same
    simp only [shapeOf]
    rw [bind_value (shape_extends p mid out frame a inner first)]
    obtain ⟨x,steps⟩ := inner
    change Except.ok _ = _ at rest
    cases rest; rfl
  | .index a i, sh, h => by
    obtain ⟨inner,mid,first,rest⟩ := bind_success h
    have same : mid = s := shape_readonly p a s mid inner first
    subst same
    obtain ⟨t,mid',typed,last⟩ := bind_success rest
    have same' : mid' = mid := type_readonly p a mid mid' t typed
    subst same'
    simp only [shapeOf]
    rw [bind_value (shape_extends p mid' out frame a inner first),
      bind_value (preserves_place p mid' out mid' a t frame typed)]
    change Except.ok _ = _ at last
    cases last; rfl

/-- The check accepts, and keeps the state, in ordinary type checking when
the place goes through no element of an `Int`. -/
theorem elem_plain (p : Program) (q : Place) (check : CheckM Unit) (s : State)
    (plain : (intIndexed p q).run s = .ok (false,s)) : (rejectIntElem p q check).run s = .ok ((),s) := by
  unfold rejectIntElem
  rw [StateT.run_bind,plain]; rfl

/-- After releases that keep the shape of every binding, a place that goes
through no element of an `Int` still goes through none. -/
theorem plain_same (p : Program) (q : Place) (s out : State) (frame : Same s out)
    (plain : (intIndexed p q).run s = .ok (false,s)) : (intIndexed p q).run out = .ok (false,out) := by
  cases g : (shapeOf p q).run out with
  | error _ =>
    show tryCatch ((shapeOf p q >>= fun x => pure (x.2.contains .intElem)).run out) _ = _
    rw [StateT.run_bind,g]; rfl
  | ok pair =>
    obtain ⟨sh,mid⟩ := pair
    have same : mid = out := shape_readonly p q out mid sh g
    subst same
    have back := shape_extends p mid s frame.bwd q sh g
    rw [indexed_shape p q s sh back] at plain
    rw [indexed_shape p q mid sh g]
    have flag : sh.2.contains .intElem = false := by
      simp only [Except.ok.injEq,Prod.mk.injEq] at plain; exact plain.1
    rw [flag]

end MojoGrimoire.Check.TypeCleanup
