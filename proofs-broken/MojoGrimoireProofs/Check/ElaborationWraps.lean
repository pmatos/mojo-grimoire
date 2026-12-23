import MojoGrimoire.Elab.Operations

/-!
Where the second pass of elaboration puts its releases. That pass takes an
expression with no releases and wraps some of its operations in
`withDrops`: each call, method call, operator, list literal other than one
of `Int`s, `List[u](…)` and explicit copy, with its own schedule. The right operand of `and` and
`or`, and an index, may carry the releases due after them in a second,
outer wrapper. Nothing else changes: places, transfers, literals and
hidden cells keep their form, and so do the receiver and the indices of a
place, but for the wrappers inside the indices. `Wraps e e'` relates an
expression to such a wrapping of it, so that a result about the elaborated
form needs to know only where releases may be, not which ones elaboration
chose.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab

mutual
/-- The place `p` holds no `withDrops` in its indices. -/
def placeDropFree : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => placeDropFree p
  | .index p i => placeDropFree p && exprDropFree i

/-- The expression `e` holds no `withDrops`. -/
def exprDropFree : Expr → Bool
  | .int _ | .bool _ | .str _ => true
  | .place p | .transfer p | .copy p => placeDropFree p
  | .call _ args | .list _ args | .listInit _ args => listDropFree args
  | .method p _ args => placeDropFree p && listDropFree args
  | .unary _ a | .temp _ a => exprDropFree a
  | .binary _ a b => exprDropFree a && exprDropFree b
  | .withDrops .. => false

/-- The expressions `es` hold no `withDrops`. -/
def listDropFree : List Expr → Bool
  | [] => true
  | e :: es => exprDropFree e && listDropFree es
end

/-- An operation whose operands use no place directly releases nothing
around it. -/
theorem drops_empty (ctx : Ctx) (top : Bool) (keep : List Place) (f : Place → Bool) (after : List Place)
    (ds : List (List Place × Bool)) (h : ∀ d ∈ ds, d.1 = []) :
    (opDrops ctx.owned ds after).1 ++ (splitPost ctx (if top then diff (opDrops ctx.owned ds after).2.1 keep
      else (opDrops ctx.owned ds after).2.1)).1 ++
      (if top then (splitPost ctx (if top then diff (opDrops ctx.owned ds after).2.1 keep
        else (opDrops ctx.owned ds after).2.1)).2.filter f
        else (splitPost ctx (if top then diff (opDrops ctx.owned ds after).2.1 keep
          else (opDrops ctx.owned ds after).2.1)).2) = [] := by
  have byRef := fold_empty (ds.filter (!·.2)) fun d m => h d (List.mem_filter.mp m).1
  have byVal := fold_empty (ds.filter (·.2)) fun d m => h d (List.mem_filter.mp m).1
  simp only [opDrops,byRef,byVal]
  cases top <;> simp [splitPost,diff,outerOnly]

end MojoGrimoire.Check.TypeCleanup
