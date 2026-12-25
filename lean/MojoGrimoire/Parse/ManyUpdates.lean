import MojoGrimoire.Parse.Hoist
import MojoGrimoire.Parse.Subscripts

/-!
`q[…] op= e` for a struct with several getters or setters, or with ones that take no index
(#2047). The indices are evaluated first, then `e`. The getter that they choose gives a
value, the operator changes it, and the setter that fits the indices and that value
takes it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The struct value and the indices that the place `p` names, when an augmented
assignment to it has a getter or a setter to choose, or neither takes an index. A getter
that returns a reference needs no setter. -/
def manyParts? (prog : Program) (env : TyEnv) (p : Place) : Option (Place × List Expr) := do
  let .index q i := p | none
  let some (.struct s) := (inferPlace prog env q).ty | none
  guard ((attribute? i).isNone && !isLibraryName s && !isTupleName s && (rangeType? (.struct s)).isNone)
  let args := (indices? i).getD [i]
  let (gets, sets) := (indexCallees prog s "__getitem__", indexCallees prog s "__setitem__")
  guard (!gets.isEmpty && !sets.isEmpty && gets.all (·.cand.fd.origin.isNone))
  guard (gets.length > 1 || sets.length > 1 || args.isEmpty)
  return (q, args)

/-- The operands of the statement `st`, inferred, if it is such an assignment. -/
def manyOperands? (prog : Program) (env : TyEnv) (st : Stmt) : Option (List Expr) := do
  let .expr (.call f [.place p, e]) := st | none
  let _ ← augOps.lookup f
  let (q, args) ← manyParts? prog env p
  return (.place q :: args ++ [e]).map fun e => (inferExpr prog env .unknown (splitKeyword e).2).1

/-- Adds the statements that `q[args] op= e` is, by the callee `f` of the operator, where
`e` makes the operand. -/
def BodyScope.updateMany (sc : BodyScope) (f : Name) (q : Place) (args : List Expr) (e : LowerM Expr) :
    LowerM Unit := do
  let q ← sc.hoistPlace q
  let args ← args.mapM fun a => do
    let (x, a) := splitKeyword a
    let a ← sc.hoist a
    return match x with
      | some x => keywordArg x a
      | none => a
  let e ← sc.hoist (← e)
  let h ← hiddenName
  sc.emit (.decl h .unknown (some (bindMethod sc.prog (← get).env q "__getitem__" args)))
  sc.emit (.expr (.call f [.place (.var h), e]))
  -- The value has the type that the getter gives, so only the setter converts it.
  sc.emit (storesAlone (storeIndices sc.prog (← get).env q args (← sc.heldValue h)))

end MojoGrimoire.Parse
