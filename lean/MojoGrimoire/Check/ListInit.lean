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

/-- Whether each of the arguments `es` of `range`, after its first when
`later` holds, is a `Bool`, or an open literal of them; a later argument
may also be made of integer literals (`intLiteral`), and be an empty
literal. -/
def boolForm {r : List Expr} (typeArg : Below Expr Ty r) (later : Bool) :
    (es : List Expr) → sizeOf es ≤ sizeOf r → CheckM Bool
  | [], _ => pure true
  | e :: es, h => do
    let fits ← match e, h with
      | .list _ [], _ => pure later
      | .list _ es', h => boolForm typeArg later es' (by below_bound h)
      | e, h =>
        if later && intLiteral e then pure true
        else do pure ((← typeArg e (by below_bound h)) == .bool)
    pure (fits && (← boolForm typeArg later es (by below_bound h)))
  termination_by es => sizeOf es

/-- The error of arguments `args` of `range` that fit no list, in the
argument of a list's `__init__`: when the first is a `Bool`, and each after
it a `Bool` or an integer literal, the call of `range` resolves, and the
list takes no such range (`noMatchingMethod`); else `range` itself has no
form for them (`noMatchingInit`). -/
def rangeMisfit (u : Ty) (args : List Expr) (typeArg : Below Expr Ty args) :
    CheckM CheckError := do
  let form : CheckM Bool := match args, typeArg with
    | a :: as, typeArg => do
      let first ← boolForm typeArg false [a] (by cases as <;> simp <;> omega)
      pure (first && (← boolForm typeArg true as (by simp)))
    | [], _ => pure false
  if ← inTypePhase form then pure (.noMatchingMethod "__init__")
  else pure (.noMatchingInit (.list u))

/-- Checks the argument `e` of a new list of elements of type `u`: a place
is located and read, an open literal typed by its elements
(`iterableLiteralTy`), a call of the standard library's `range` checked by
`rangeList`, and any other value checked, by reference when it names a
location. Its type must be a source that the list copies (`iterableFits`).
`method` tells that the call is `__init__` on a list, whose misfit is
`noMatchingMethod`, and not `List[u](e)`, whose misfit is
`noMatchingInit`. -/
def checkListSource (prog : Program) (u : Ty) (method : Bool) (e : Expr)
    (checkIndices : (p : Place) → sizeOf p < sizeOf e → CheckM Unit)
    (typeArg : (a : Expr) → sizeOf a < sizeOf e → CheckM Ty)
    (check : (a : Expr) → sizeOf a ≤ sizeOf e → Bool → CheckM Ty) : CheckM Ty := do
  let misfit : CheckError :=
    if method then .noMatchingMethod "__init__" else .noMatchingInit (.list u)
  let t ← match shape : e with
    | .place p => do
      checkIndices p (by rw [shape]; simp)
      iterableFits prog u (← placeTy prog p) misfit
      readPlace prog p
    | .str _ => throw misfit
    | _ => do
      let whole (_ : Unit) : CheckM Ty := do check e (Nat.le_refl _) (← locOf prog e).isSome
      let t ← match inner : e with
        | .list .unknown es => do
          iterableLiteralTy prog misfit es (← checkIterableElems prog u misfit (r := es)
            (fun a h => check a (by rw [inner]; simp; omega) false) es (Nat.le_refl _))
        | .call f args | .withDrops (.call f args) _ _ _ =>
          if builtinRange prog f && (← findVar f).isNone then do
            have smaller : sizeOf args < sizeOf e := by rw [inner]; simp <;> omega
            let types : Below Expr Ty args := fun a h =>
              typeArg a (by omega)
            endDrops prog (wrappedDrops e) (← rangeList prog u args.length
              (typeRangeArgs types true args (Nat.le_refl _))
              (readRangeArgs prog (r := args)
                (fun p h => checkIndices p (by omega))
                (fun a h => check a (by omega) false) args (Nat.le_refl _))
              (if method then rangeMisfit u args types else pure misfit) misfit)
          else whole ()
        | _ => whole ()
      iterableFits prog u t misfit
      pure t
  for q in ← changedArgs prog [⟨.ref, "iterable", t⟩] [e] do changePlace prog q
  pure (.list u)

end MojoGrimoire.Check
