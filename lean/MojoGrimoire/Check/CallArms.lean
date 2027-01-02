import MojoGrimoire.Check.ArgOrder
import MojoGrimoire.Check.Binary
import MojoGrimoire.Check.ListInit
import MojoGrimoire.Check.Invocation
import MojoGrimoire.Check.ValueCall
import MojoGrimoire.Check.RefCall

/-!
Two forms of call that the checking of expressions hands over: a call of
a name that the program does not declare, which may be one of the
standard library's (`builtinCall`), and a method call (`checkMethodCall`).
Each takes, as functions, the checks of its arguments that recurse into
the checking of expressions (`MojoGrimoire.Check.checkExprAs`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The call that inference writes where a variable, whose name is its
argument, would die without one of its parts (#1906). No program can name it. -/
def endsBroken : Name := "$broken"

/-- Whether the call of `f` with `n` arguments lacks the parameters in brackets of the
generic type `f`: with no argument nothing around the call gives them, not even a
variable with the full type, and the errors of the library take none (#1918). A type that
no file imports has no name. `List(e)` whose elements have no type is one too. -/
def lacksBrackets (prog : Program) (f : Name) (n : Nat) : Bool :=
  n == 0 && ["Array", "Dict", "Optional", "Span", setTypeCall, counterCall].contains f ||
    n == 1 && f == "List" ||
    collectionGenerics.contains f && prog.imported.contains f &&
      (n == 0 || ["DictKeyError", "EmptyOptionalError"].contains f)

/-- The type of a call of `f` with the arguments `args`, a name that the
program does not declare, whose lookup failed with `err`: the current
error `$caught`, a new `Error` or a `raise` with its message, `iter` and
`next`, `range` and the cursor of a range loop. A generic type without its parameters
fits no initializer (`lacksBrackets`). A misfit of a call's
arguments, of an overload or of an initializer is reported once the arguments are typed; any other
failed lookup may be a method of a string (`rejectStringMethod`).
`typing` types the arguments, `owning` their own expressions, `printing`
checks the message of an error, and `check` matches the arguments with
parameters. `indices`, `typeArg` and `expr` check a part of an argument
of `range`. -/
def builtinCall (prog : Program) (f : Name) (args : List Expr) (err : CheckError)
    (typing owning : CheckM Unit) (printing : CheckM (List Nat))
    (check : List Param → CheckM (List (List Place × Nat)))
    (indices : Below Place Unit args) (typeArg expr : Below Expr Ty args) : CheckM Ty :=
  match f, args, err with
  | "$caught", ts, .unknownVariable _ => pure ((operandTypes ts).head?.getD (errorTy prog))
  | "$catch", _, .unknownVariable _ => pure .bool
  | "$throw", [.transfer (.var x)], .unknownVariable _ | "$throw", [.place (.var x)], .unknownVariable _ => do
    let t := (← operandTy prog (.place (.var x))).getD .unknown
    checkThrow prog t x (operation (check [⟨.owned, "error", t⟩]) fun _ => pure ())
  | "$unhandled", _, .unknownVariable _ => throw .unhandledError
  | "$noCommon", _, .unknownVariable _ => throw .noCommonError
  -- `var x` and `ref x` name nothing that has a type (`Parse.declaredHere`).
  | "$var", _, .unknownVariable _ | "$ref", _, .unknownVariable _ => throw (.invalidType .unknown)
  | "$misraised", [.list t [], .list u []], .unknownVariable _ => throw (.typeMismatch u t)
  | "$broken", [.str x], .unknownVariable _ => do
    flowThrowAt .ends (.partiallyDestroyed x)
    pure .noneType
  | "Error", _, .unknownVariable _ | "$raise", _, .unknownVariable _ =>
    checkErrorCall f args (operation printing (finishPrint prog args))
  | "iter", _, .unknownVariable _ | "next", _, .unknownVariable _ =>
    checkIteration prog f args owning check
  | "range", es, .unknownVariable _ => do
    finishRangeLoads prog es (← checkRange prog .value es indices typeArg expr)
  | rangeMore, [.place (.var x)], .unknownVariable _
  | rangeNext, [.place (.var x)], .unknownVariable _ =>
    checkCursor prog x (f == rangeNext)
  | g, [e], .unknownVariable _ => do
    if g == vectorIndex || g == knownVectorIndex then
      typing
      let t := (← operandTy prog e).getD .unknown
      operation (check [⟨.read, "self", t⟩]) fun _ => pure ()
      instThrow (vectorIndexError g t e)
      pure .int
    else if lacksBrackets prog g 1 then rejectAfter typing (.noMatchingInit .unknown)
    else rejectStringMethod prog f args typing err
  | g, _, .unknownVariable _ =>
    if lacksBrackets prog g args.length then rejectAfter typing (.noMatchingInit .unknown)
    else rejectStringMethod prog f args typing err
  | _, _, .unexpectedKeyword _ =>
    if mlirLate f then do instRecord (.fail err); pure .noneType else rejectAfter typing err
  | _, _, .arityMismatch .. | _, _, .missingMethod ..
  | _, _, .noMatchingInit .. | _, _, .ambiguousCall .. | _, _, .badUnpack | _, _, .invalidType .. | "$chainmisfit", _ :: _, _ =>
    rejectAfter typing err
  | "$elements", _, .typeMismatch .. => rejectAfter typing err
  | _, _, .noMatchingMethod _ =>
    if (failedOperator f).isSome || (mlirError? f).isSome then rejectAfter typing err else rejectStringMethod prog f args typing err
  | _, _, _ => if (mlirError? f).isSome then rejectAfter typing err else rejectStringMethod prog f args typing err

/-- The type of the elements that the method `m` of the type `t` searches, if it is a search. -/
def searchedElem? (prog : Program) (t : Ty) (m : Name) : Option Ty :=
  if !searchMethods.contains (listMethodName m) then none else
  match t with
  | .list u => some u
  | .array u _ => if m == "__contains__" then some u else none
  | .struct s => do
    guard (isSequenceTy t)
    let fd ← (findStruct prog s).bind (findMethod · "append")
    pure (← fd.params[1]?).ty
  | _ => none

/-- The error of a search for the one argument of `args` among elements that have no equality: a mismatch
of types when it is no such element, and else that of the constraint (`constraintError`). Only an
`Optional` takes a value of another type. -/
def searchMisfit (prog : Program) (t : Ty) (m : Name) (args : List Expr) : CheckM (Option CheckError) := do
  let (some u, [a]) := (searchedElem? prog t m, args) | return none
  if heldEquatable prog u || !(t matches .struct _) && !unprovenMethod prog t m then return none
  let v := (← operandTy prog a).getD u
  pure (some (if v == u || isOptionalTy u then constraintError prog t m else .typeMismatch u v))

/-- The error of a question about the layout of a type (`layoutMethods`) whose brackets have no type that a value has:
a number, a trait, a generic type by its name alone, or a type that leaves out an origin (`unboundTy`). Neither
function takes it. -/
def layoutError? (prog : Program) (p : Place) (m : Name) : Option CheckError := do
  guard (layoutMethods.any (·.2 == m))
  let .deref _ (.list (.listIter t@(.struct s) _) _) := p | none
  guard (s.startsWith "$#" || [.generic, .trait].contains (nameKind prog s))
  if let some x := unboundHead? t then if nameKind prog x == .unknown then return .unknownVariable x
  return .noMatchingInit t

/-- The type of the method call `p.m(args)`, once `indices` has checked
the indices of `p`. The initializer of a list `p.__init__(e)` takes its
one source `e` as `source` checks it, at the type of the list's
elements, and with no argument makes an empty list; any other number of
arguments fits no overload. Any other method is resolved on the type of
`p` and its arguments matched with its signature, projected by `project`,
by `check`, the receiver first (`methodCall`); a receiver that is the
whole value of a call, which no reference gives, is held for its `self`.
`typing` types the arguments and `owning` their own expressions. -/
def checkMethodCall (prog : Program) (asRef : Bool) (p : Place) (m : Name) (args : List Expr)
    (project : Signature → Signature) (indices typing owning : CheckM Unit)
    (check : Fit → ArgLoad → List Param → CheckM (List (List Place × Nat)))
    (source : Ty → CheckM Ty) : CheckM Ty := do
  if let some e := layoutError? prog p m then throw e
  indices
  let t ← placeTy prog p
  match listInitElem t m, args with
  | some u, [_] => do
    readInitReceiver prog p
    source u
  | some u, _ => do
    readInitReceiver prog p
    unless args.isEmpty do rejectAfter owning (.noMatchingMethod m)
    pure (.list u)
  | none, _ => do
    checkOptions prog (methodCallee (typeName t) m) args
    rejectMisfit (← searchMisfit prog t m args) typing
    let sig ← settledSig prog (← resolveMethodArgs prog t m args typing) p args
    let held ← match p with
      | .deref _ e => do pure !(← refCall prog e)
      | _ => pure false
    let r ← methodCall prog asRef p t m args (project sig) owning (held := held) fun fit =>
      check fit (if t matches .struct _ then .call else .value) sig.params
    afterMethod prog t p m
    pure r

end MojoGrimoire.Check
