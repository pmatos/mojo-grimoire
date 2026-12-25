import MojoGrimoire.Check.Compare
import MojoGrimoire.Check.ErrorTypes
import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.Operation

/-!
The arguments of the standard library's `range` (#121, #1029, #239),
which the checking of expressions
(`MojoGrimoire.Check.Expr`) types and then reads in the compiler's order of
passes, as `checkRange` says. Each check is given the checks of the
expressions and places inside the arguments (`Below`), so that it lives
outside the mutual block of the expression checker.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Types the elements `es` of an open literal that is an argument of
`range`, and gives whether every element that is not a literal, at any
depth, has the type `elem`, typed by `typeArg`, and whether its first
element, at any depth, is an empty literal: such a literal fits no form of
`range` (#121). -/
def typeLiteral {r : List Expr} (elem : Ty) (typeArg : Below Expr Ty r) :
    (es : List Expr) → sizeOf es ≤ sizeOf r → CheckM (Bool × Bool)
  | [], _ => pure (true, true)
  | e :: es, h => do
    let (ints, empty) ← match e, h with
      | .list .unknown es', h | .list .int es'@([]), h | .list .int es'@(_ :: _ :: _), h =>
        typeLiteral elem typeArg es' (by below_bound h)
      | e, h => do pure ((← typeArg e (by below_bound h)) == elem, false)
    let (ints', _) ← typeLiteral elem typeArg es (by below_bound h)
    pure (ints && ints', empty)
  termination_by es => sizeOf es

/-- Types the arguments of the standard library's `range`, each in the
type phase (`inTypePhase`), and gives whether one fits no form
of `range`, whose first argument has the type `elem`, and whether one is an
open literal of values of `elem`, which the
compiler takes for one of them and rejects only when it instantiates the call
(#121). An error of typing is thrown, in any argument; a literal is typed
by `typeLiteral`, and any other argument by `typeArg`. A literal whose first
element, at any depth, is an empty literal fits no form as the `first`
argument, and is such a literal after it. -/
def typeRangeArgs {r : List Expr} (elem : Ty) (typeArg : Below Expr Ty r) (first : Bool) :
    (as : List Expr) → sizeOf as ≤ sizeOf r → CheckM (Bool × Bool)
  | [], _ => pure (false, false)
  | a :: as, h => do
    let (misfit, literal) ← inTypePhase (match a, h with
      | .list .unknown es, h | .list .int es@([]), h | .list .int es@(_ :: _ :: _), h => do
        let (ints, empty) ← typeLiteral elem typeArg es (by below_bound h)
        pure (if ints && !(first && empty) then (false, true) else (true, false))
      | a, h => do pure ((← typeArg a (by below_bound h)) != elem, false))
    let (misfit', literal') ← typeRangeArgs elem typeArg false as (by below_bound h)
    pure (misfit || misfit', literal || literal')
  termination_by as => sizeOf as

/-- Reads the arguments `as` of `range`, typed by `typeRangeArgs`, in
order, as numbers passed to `read` parameters, and an open literal's
elements in turn: a place once `checkIndices` has checked its indices, and
any other argument by `check`. An error of the instantiation phase is
recorded (`lateErrors`), and the arguments and elements after it still
read. The length of a Boolean literal is checked before the numeric
constraint on the range (#1029). -/
def readRangeArgs (prog : Program) {r : List Expr} (checkIndices : Below Place Unit r)
    (check : Below Expr Ty r) : (as : List Expr) → sizeOf as ≤ sizeOf r → CheckM RangeArgs
  | [], _ => pure {}
  | a :: as, h => do
    let read ← match a, h with
      | .list .unknown es, h | .list .int es@([]), h | .list .int es@(_ :: _ :: _), h => do
        let r ← readRangeArgs prog checkIndices check es (by below_bound h)
        pure { r with literal := r.literal || es.length != 1 }
      | .place p, h => lateErrors (do
        checkIndices p (by below_bound h)
        let _ ← readPlace prog p
        pure { reads := [(← lateLocs prog (.place p), ← mark)] })
      | a, h => lateErrors (do
        let _ ← check a (by below_bound h)
        pure { reads := [(← lateLocs prog a, ← mark)] })
    pure (read.append (← readRangeArgs prog checkIndices check as (by below_bound h)))
  termination_by as => sizeOf as

/-- Whether each of the arguments `es` of `range`, after its first when
`later` holds, is a `Bool`, or an open literal of them; a later argument
may also be made of integer literals (`intLiteral`), and be an empty
literal. -/
def boolForm {r : List Expr} (typeArg : Below Expr Ty r) (later : Bool) :
    (es : List Expr) → sizeOf es ≤ sizeOf r → CheckM Bool
  | [], _ => pure true
  | e :: es, h => do
    let fits ← match e, h with
      | .list .unknown [], _ | .list .int [], _ => pure later
      | .list .unknown es', h | .list .int es', h => boolForm typeArg later es' (by below_bound h)
      | e, h =>
        if later && intLiteral e then pure true
        else do pure ((← typeArg e (by below_bound h)) == .bool)
    pure (fits && (← boolForm typeArg later es (by below_bound h)))
  termination_by es => sizeOf es

/-- Whether the first argument of `range` is a `Bool` and the others
can take its type. In that case the range resolves, but instantiating
it fails the numeric constraint. -/
def boolRange (args : List Expr) (typeArg : Below Expr Ty args) : CheckM Bool :=
  match args, typeArg with
  | a :: as, typeArg => inTypePhase do
    let first ← boolForm typeArg false [a] (by cases as <;> simp <;> omega)
    pure (first && (← boolForm typeArg true as (by simp)))
  | [], _ => pure false

/-- Where a range is consumed. List construction supplies its own
diagnostic for an incompatible range (#121). -/
inductive RangeUse where
  | list (elem : Ty) (misfit : CheckError)
  | value

/-- Type every argument before resolving the range, whose elements have the
type `elem` that its first argument gives, then read the
arguments once, keeping the places of earlier arguments live until the
last, and check the steps of its late getters (`settleOperands`). A list
rejects a range of another type before instantiation, once its arguments are read. For other
uses the constraint on the elements (`RangeType.supported`) waits until after flow and constant-index checks.
An integer literal of the wrong length also fails at instantiation. -/
def checkRange (prog : Program) (use : RangeUse) (args : List Expr)
    (indices : Below Place Unit args) (typeArg check : Below Expr Ty args) : CheckM Ty := do
  let first ← operandTy.rangeElem prog args
  let elem := if first == .bool then .int else first
  let result (elem : Ty) := RangeType.ofArity args.length elem
  let bad := CheckError.noMatchingInit (match use with
    | .list u _ => .list u
    | .value => (result .int).ty)
  let s ← get
  let (misfit, literal) ← typeRangeArgs elem typeArg true args (Nat.le_refl _)
  set s
  unless rangeArity args.length do throw bad
  if misfit && (use matches .list _ (.noMatchingInit _)) then throw bad
  let boolean ← if misfit then boolRange args typeArg else pure false
  set s
  if misfit && !boolean then throw bad
  if let .list u misfit := use then
    if u != elem || boolean then
      discard (readRangeArgs prog indices check args (Nat.le_refl _))
      throw misfit
  let t := result (if boolean then .bool else elem)
  operation (readRangeArgs prog indices check args (Nat.le_refl _)) fun r => do
    recheckLocs prog r.reads
    settleOperands prog (.arguments (rangeParams args.length elem) false) args
    instCheck do
      if let some err := r.index then throw err
      if literal || r.literal then throw bad
      if !t.supported then throw (CheckError.violatedConstraint t.elem "range")
    pure t.ty

/-- Resolve a method call with the given arguments, whether the result
is used as a value or a reference. A slice cannot supply a range's
index. A range cannot initialize a scalar through its overloaded constructor.
Inspect open literals element by element: one mixed or unresolved
element can leave the entire literal without a type. Type the arguments
before reporting the misfit. -/
def resolveMethodArgs (prog : Program) (t : Ty) (m : Name) (args : List Expr)
    (typing : CheckM Unit) : CheckM Signature := do
  if (rangeType? t).isSome && (sliced m).isSome then
    rejectAfter typing (.typeMismatch .int .unknown)
  if m == "__init__" && (t matches .num _ | .bool) then
    if ← args.anyM containsRange then
      rejectAfter typing (.noMatchingMethod m)
  calledMethodSig prog t m args typing
where
  holdsRange : Ty → Bool
    | .array t _ => holdsRange t
    | t => (rangeType? t).isSome
  containsRange : Expr → CheckM Bool
    | .withDrops e .. => containsRange e
    | .list .unknown es => es.attach.anyM fun ⟨e, _⟩ => containsRange e
    | e => do pure ((← operandTy prog e).any holdsRange)

/-- The free iterator functions use the argument's type, even inside
a larger expression. Arity and mutability are checked before permission
to raise. An integer or Boolean place can change, but is no iterator.
Leave unrelated collections to their own iteration rules (#1214).
For them, preserve the surrounding error after typing the operands. -/
def checkIteration (prog : Program) (f : Name) (args : List Expr) (typing : CheckM Unit)
    (check : List Param → CheckM (List (List Place × Nat)))
    (fallback : CheckError := .unknownVariable f) : CheckM Ty := do
  let advance := f == "next"
  let [a] := args |
    rejectAfter typing (if advance then .arityMismatch f 1 args.length else .noMatchingInit .unknown)
  let some t ← operandTy.argumentTy prog a |
    rejectAfter typing (match a with
      | .funRef g => if isAmbiguousName g then .ambiguousCall f else fallback
      | _ => fallback)
  let iterator (ty : Ty) := Param.mk .mutable "iterator" ty
  let some u := iterationResult f t | do
    if advance && (dataStruct prog (typeName t)).isSome then discard (check [iterator t])
    unless iterationMisfit t || advance && (t matches .list _ | .array .. | .string) do rejectAfter typing fallback
    unless advance do rejectAfter typing (.noMatchingInit .unknown)
    -- A scalar leaves the iterator type unresolved. A place must be
    -- mutable first, but an Int lane must fit before write-back (#222).
    discard (check [iterator .unknown])
    throw (.typeMismatch .unknown t)
  let params := [if advance then iterator t else ⟨.read, "iterable", t⟩]
  operation (check params) fun marks => do
    checkRaises advance (errorKind prog (stopTy prog))
    finishCall prog false false f ⟨none, params, u, none, false⟩ args marks

/-- A cursor test reads the snapshot. Advancing also requires a mutable
slot and has the element type of the range. Require the constraint on it
here too for hand-built core expressions with no range constructor. -/
def checkCursor (prog : Program) (x : Name) (advance : Bool) : CheckM Ty := do
  let t ← readPlace prog (.var x)
  let some r := rangeType? t | throw (CheckError.missingMethod t "__iter__")
  if advance then requireMutable (.var x)
  unless r.supported do instThrow (.violatedConstraint r.elem "range")
  pure (if advance then r.elem else .bool)

end MojoGrimoire.Check
