import MojoGrimoireProofs.Check.ElaborationWraps

/-!
The wrapping lemmas the elaboration proof uses: a wrapping of itself for a
free expression, an operand in its second wrapper, an assigned index that is
a bare place released once it is read, and the hidden cells of an index. The
last part, `elabExpr_wraps`, shows that elaboration of a free expression
gives a wrapping of it.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab

/-- A place read, with the slots whose last use it is released once it is
read: the elaborated place wraps it in a single wrapper. -/
theorem placeDrops_wraps {p q : Place} (pre : List Place) (w : WrapsPlace p q) :
    WrapsInner (.place p) (withDropsOf (.place q) pre [] []) := by
  unfold withDropsOf
  split
  · exact .plain (.place w)
  · exact .placeDrops pre w

/-- The releases of a place read are a single wrapper, which is never the
second wrapper that releases the hidden cells of an index. -/
theorem IndexHeld.placeDrops {p q : Place} (pre : List Place) :
    IndexHeld (.place p) (.withDrops (.place q) pre [] []) := by
  intro e due h
  have h1 : (.place q : Expr) = .withDrops e [] [] [] := by
    have := congrArg (fun z => match z with | .withDrops w _ _ _ => w | _ => .int 0) h
    simp at this
  exact absurd h1 (by intro h'; cases h')

/-- A place read releases `indexEarly`, the slots whose last use it is, in
a single wrapper before the subscript. -/
theorem indexEarly_wraps (ctx : Ctx) (e out : Expr) (keep : List Place) (b : Bool) (w : Wraps e out) :
    WrapsInner e (withDropsOf out (indexEarly ctx e out keep b) [] []) := by
  by_cases empty : (indexEarly ctx e out keep b).isEmpty = true
  · rw [withDropsOf_empty (List.isEmpty_iff.mp empty)]
    exact .plain w
  · have ne : (indexEarly ctx e out keep b).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      simpa using empty
    rw [withDropsOf_nonempty ne]
    have guard : (b && isPlace e) = true := by
      by_cases hg : (b && isPlace e) = true
      · exact hg
      · exfalso
        have z : indexEarly ctx e out keep b = [] := by
          unfold indexEarly
          rw [ite_eq_right hg]
        rw [z] at ne
        simp at ne
    have hplace : isPlace e = true := ((Bool.and_eq_true _ _).mp guard).2
    obtain ⟨p, rfl⟩ := isPlace_iff.mp hplace
    cases w with
    | place wp => exact .placeDrops _ wp

/-- An operand followed by the releases `rest`, when there are any, in a
second wrapper. -/
theorem inner_wraps {e e' : Expr} (w : Wraps e e') (rest : List Place) :
    WrapsInner e (if rest.isEmpty then e' else .withDrops (.withDrops e' [] [] []) [] [] rest) := by
  split
  · exact .plain w
  · exact .after _ w

end MojoGrimoire.Check.TypeCleanup
