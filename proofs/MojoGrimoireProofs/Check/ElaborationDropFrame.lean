import MojoGrimoireProofs.Check.ElaborationWraps
import MojoGrimoireProofs.Check.ElaborationHidden
import MojoGrimoireProofs.Check.ElaborationTypePreCall
import MojoGrimoireProofs.Check.ElaborationOperationCleanup

/-!
The frame of the second-pass induction of #38. The source check of an
expression runs in one state and the check of its wrapping (`Wraps`) in
another of the same shape (`Same`), quiet and outside instantiation, in
which every place that a wrapper releases is destructible (`Start`). A
check `act'` follows a check `act` (`Follows`) when whatever `act`
gives, `act'` gives too, related by `R`, in a state of the same shape
that keeps the bindings, the reachability, the phase and the setting of
every check of the state it started from (`Frame`). Each place of a
wrapping has the same form once the releases are erased (`stripPlace`), so
it has the same type and the same root.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

theorem Same.symm {s out : State} (h : Same s out) : Same out s := by
  refine ⟨h.1.symm,?_⟩
  rw [h.2]

/-- Two states of the same shape stay of the same shape when each keeps
its own. -/
theorem Same.across {s lowered mid out : State} (same : Same s lowered) (src : Same s mid) (low : Same lowered out) :
    Same mid out :=
  src.symm.trans (same.trans low)

mutual
/-- A wrapping erases to the expression it wraps. -/
theorem Wraps.strip {e e' : Expr} : Wraps e e' → stripExpr e = stripExpr e'
  | .int _ | .bool _ | .str _ => rfl
  | .place w | .transfer w => by simp only [stripExpr,w.strip]
  | .copy (pre := pre) (early := early) (post := post) w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .call (pre := pre) (early := early) (post := post) w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .method (pre := pre) (early := early) (post := post) w ws => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip,ws.strip]
  | .unary (pre := pre) (early := early) (post := post) w _ => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .arith (pre := pre) (early := early) (post := post) _ a b _ => by
    unfold withDropsOf; split <;> simp only [stripExpr,a.strip,b.strip]
  | .logic (pre := pre) (post := post) _ a b => by
    unfold withDropsOf; split <;> simp only [stripExpr,a.strip,b.strip]
  | .intList w => by simp only [stripExpr,w.strip]
  | .list (pre := pre) (early := early) (post := post) _ w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .listInit (pre := pre) (early := early) (post := post) w => by
    unfold withDropsOf; split <;> simp only [stripExpr,w.strip]
  | .temp w => by simp only [stripExpr,w.strip]

theorem WrapsInner.strip {e e' : Expr} : WrapsInner e e' → stripExpr e = stripExpr e'
  | .plain w => w.strip
  | .after _ w => by simp only [stripExpr,w.strip]
  | .placeDrops _ w => by simp only [stripExpr,w.strip]

theorem WrapsList.strip {es es' : List Expr} : WrapsList es es' → stripExprs es = stripExprs es'
  | .nil => rfl
  | .cons w ws => by simp only [stripExprs,w.strip,ws.strip]

theorem WrapsPlace.strip {p q : Place} : WrapsPlace p q → stripPlace p = stripPlace q
  | .var _ => rfl
  | .field _ w | .transferred w => by simp only [stripPlace,w.strip]
  | .index w i _ => by simp only [stripPlace,w.strip,i.strip]
end

end MojoGrimoire.Check.TypeCleanup
