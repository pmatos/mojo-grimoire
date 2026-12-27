import MojoGrimoire.Check.ArgOrder
import MojoGrimoire.Check.Change
import MojoGrimoire.Check.Elems
import MojoGrimoire.Check.Loc
import MojoGrimoire.Check.Methods
import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Check.Range

/-!
The one argument of a new list, `List[u](e)` or `xs.__init__(e)` on a list
`xs` of `u` (#103, #1222), which the checking of expressions
(`MojoGrimoire.Check.Expr`) shares between the two calls. Each check is
given the checks of the expressions and places inside the argument, so that
it lives outside the mutual block of the expression checker. The two calls
differ in the error of an argument that fits no initializer of the list:
a construction has no matching initialization, and a method call no
matching method.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Reads the receiver `p` of a call of `__init__` on a list when the call
evaluates it, through a subscript or a transfer (`evaluatedReceiver`): a
variable, or a field of one, is not used. -/
def readInitReceiver (prog : Program) (p : Place) : CheckM Unit := do
  if evaluatedReceiver p then let _ ← readPlace prog p

/-- Whether the misfit of `e`, the argument of a new list, comes before the
copies that its match makes: it is a subscript read late, or a literal that
holds no other, or whose first element, which gives the type of them all,
is one. -/
def misfitFirstIn (prog : Program) : Expr → Bool
  | .list _ (.list .. :: _) => true
  | .list _ es => !es.any (· matches .list ..)
  | .call f _ | .withDrops (.call f _) .. => lateGetter prog f
  | _ => false

/-- The loads of the getters among the arguments `es` of `range`, once
every argument is read; the range has the type `t`. -/
def finishRangeLoads (prog : Program) (es : List Expr) (t : Ty) : CheckM Ty :=
  finishGetterLoads prog es (.arguments (rangeParams es.length) false) t

/-- Checks the argument `e` of a new list of elements of type `u`: a place
is located and read, an open literal typed by its elements
(`iterableLiteralTy`) and built from them in their order (`bareLiteral`), a call of the standard library's `range` checked by
`checkRange`, and any other value checked, by reference when it names a
location. Its type must be a source that the list copies (`iterableFits`).
Its misfit comes before the copies that its match makes where
`misfitFirstIn` says so (`misfitBeforeCopies`). A literal after a first
element that is an `Int` is built, and copies, before that misfit.
`method` tells that the call is `__init__` on a list, whose misfit is
`noMatchingMethod`, and not `List[u](e)`, whose misfit is
`noMatchingInit`. -/
def checkListSource (prog : Program) (u : Ty) (method : Bool) (e : Expr)
    (checkIndices : (p : Place) → sizeOf p < sizeOf e → CheckM Unit)
    (typeArg : (a : Expr) → sizeOf a ≤ sizeOf e → CheckM Ty)
    (check : (a : Expr) → sizeOf a ≤ sizeOf e → (asRef late : Bool) → CheckM Ty) : CheckM Ty := do
  let misfit : CheckError :=
    if method then .noMatchingMethod "__init__" else .noMatchingInit (.list u)
  let order := if misfitFirstIn prog e then misfitBeforeCopies (discard (typeArg e (Nat.le_refl _))) else id
  let t ← order <| match shape : e with
    | .place p => do
      checkIndices p (by rw [shape]; simp)
      iterableFits prog u (← placeTy prog p) misfit
      readPlace prog p
    | .str _ => throw misfit
    | _ => do
      let whole (_ : Unit) : CheckM Ty := do check e (Nat.le_refl _) (← locOf prog e).isSome false
      let t ← match inner : e with
        | .list .unknown es => bareLiteral prog false e do
          let t ← loadLiteral prog false es (← iterableLiteralTy prog misfit es (← checkIterableElems prog u misfit (r := es)
            (fun a h => movesLater a (check a (by rw [inner]; simp; omega) false true)) es (Nat.le_refl _)))
          for q in literalTransfers es do markMoved prog q
          pure t
        | .call f args | .withDrops (.call f args) _ _ _ =>
          if builtinRange prog f && (← findVar f).isNone then do
            have smaller : sizeOf args < sizeOf e := by rw [inner]; simp <;> omega
            endDrops prog (wrappedDrops e) (← finishRangeLoads prog args
              (← checkRange prog (.list u misfit) args
                (fun p h => checkIndices p (by omega))
                (fun a h => typeArg a (by omega))
                (fun a h => check a (by omega) false true)))
          else whole ()
        | _ => whole ()
      iterableFits prog u t misfit
      pure t
  for q in ← changedArgs prog [⟨.ref, "iterable", t⟩] [e] do changePlace prog q
  reachThrough prog t e
  pure (.list u)

end MojoGrimoire.Check
