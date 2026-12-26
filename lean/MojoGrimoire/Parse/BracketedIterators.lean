import MojoGrimoire.Parse.InferExpr

/-!
Iterator functions with an argument in brackets, and `reversed` of elements in braces (#1825).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call `f(args)`, whose operands are bound, when it is `reversed` of elements in braces: they
stand for a sequence there, not for a set, and each stays where it is (#1825). -/
def reversedBraces? (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Option Expr := do
  let [.call c es@(_ :: _)] := args | none
  guard (f == "reversed" && c == setCall && (env.lookup f).isNone && libraryNames prog f)
  pure (.call f [.call "List" [.list .unknown es]])

/-- The call `c(args)` when `c` gives an iterator function a parameter in brackets. `reversed[T]` of a
sequence of elements of the type `T`, or of a dictionary with such keys, is `reversed` of it, but a literal in
brackets may be a list or an array. No declaration takes any other argument (#1825). -/
def bracketedIterator? (prog : Program) (env : TyEnv) (c : Expr) (args : List Expr) : Option Expr := do
  let .place (.index (.var f) a) := c | none
  guard ((f == "reversed" || iteratorFunctions.contains f) && builtinName prog f && (env.lookup f).isNone)
  let given := (typeArgTy prog (typeArgText a)).toOption
  let ofGiven (e : Expr) := (inferExpr prog env (given.getD .unknown) e).2 == given
  let holdsGiven (e : Expr) := match (inferExpr prog env .unknown e).2 with
    | some (.list t) | some (.array t _) => some t == given
    | some t => isDictTy t && collectionElem? prog t == given
    | none => false
  let fits := given.isSome && match args with
    | [.list _ es] => es.all ofGiven
    | [e@(.call g es)] => if g == setCall then es.all ofGiven else holdsGiven e
    | [e] => holdsGiven e
    | _ => false
  if f != "reversed" || !fits then return .call (noMatchName f) (args.map borrowedTransfer)
  if args matches [.list ..] then return .call (ambiguousName f) args
  return (reversedBraces? prog env f args).getD (.call f args)

end MojoGrimoire.Parse
