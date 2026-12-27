import MojoGrimoire.Check.Operation
import MojoGrimoire.Check.Ownership

/-!
The elements of two kinds of literal, which the checking of expressions
(`MojoGrimoire.Check.Expr`) checks one by one: a literal with no type
expected that is the argument of `List[u](…)`, and a literal of any length
but 1 where an `Int` is expected (#153, #154). Each check is given the
checks of the expressions and places inside the literal (`Below`), so that
it lives outside the mutual block of the expression checker.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Runs the check `x` of the element `e` of a literal, which moves only once the others are read (#1582). -/
def movesLater {α : Type} (e : Expr) (x : CheckM α) : CheckM α := do
  let vars := (← get).vars
  let r ← x
  unless (literalTransfers [e]).isEmpty do modify ({ · with vars })
  pure r

/-- A bare literal and the literal passed to `len` both infer the first
element before checking the rest. Save its late reads at that point and
recheck all the reads before any pending getter cleanup. -/
def recheckElements (prog : Program) (e : Expr) (es : List Expr)
    (rest : CheckM (List (List Place × Nat))) : CheckM Unit := do
  let k ← mark
  let first ← lateLocs prog e
  recheckLocs prog (literalElemLocs (e :: es) ((first, k) :: (← rest)))

/-- Checks a literal whose first element `e` has the type `u`: the rest
`es` by `rest`, given the literal's array type, then its late reads again
(`recheckElements`), and loads it (`loadLiteral`). What its elements transfer moves last, so that
`[x^, x]` copies `x` before it moves (#1582). A bare literal and the
literal passed to `len` are checked so. The names of types make no literal
(#1597), and one that lacks its parameters is no value there (`openNameError?`). -/
def checkArrayLiteral (prog : Program) (late : Bool) (e : Expr) (es : List Expr) (u : Ty)
    (rest : Ty → CheckM (List (List Place × Nat))) : CheckM Ty := do
  let t := Ty.array u (es.length + 1)
  unless declarableTy prog u do throw (typeError prog t)
  recheckElements prog e es (rest t)
  if let some e := openMember? u then throw e
  if let some e := openNameError? u then throw e
  if isTypeValueTy u then throw (.noMatchingInit t)
  let t ← loadLiteral prog late (e :: es) t
  for q in literalTransfers (e :: es) do markMoved prog q
  pure t

/-- Checks by `x` the literal `lit` with no type expected that is no
operand: as an operation of its elements, whose late getters wait for it
(`operation`). Once its elements are checked, it is built from them in
their order, a late getter called and any other element copied then
(`settleOperands`). A literal that is an operand is built so by its
operation. -/
def bareLiteral {α : Type} (prog : Program) (late : Bool) (lit : Expr) (x : CheckM α) :
    CheckM α :=
  if late then x else operation x fun a => do settleOperands prog .getters [lit]; pure a

/-- Checks the elements `es` of a literal with no type expected that is
the argument of `List[u](…)`, in order, each as passed to a `var`
parameter, by `check`, and gives the type of each, with the places it is
read from once every element is evaluated and how many changes were
recorded once it was checked; `iterableLiteralTy` gives the literal's
type. -/
def checkIterableElems (prog : Program) (u : Ty) (misfit : CheckError) {r : List Expr}
    (check : Below Expr Ty r) :
    (es : List Expr) → sizeOf es ≤ sizeOf r → CheckM (List (Ty × List Place × Nat))
  | [], _ => pure []
  | e :: es, h => do
    let t ← match e, h with
      | .list .unknown es', h => do
        iterableLiteralTy prog misfit es'
          (← checkIterableElems prog u misfit check es' (by below_bound h))
      | e, h => check e (by below_bound h)
    let k ← mark
    pure ((t, ← lateLocs prog e, k) :: (← checkIterableElems prog u misfit check es (by below_bound h)))
  termination_by es => sizeOf es

/-- The type of the first of the elements `es` of a literal where an `Int`
is expected that is no `Int`, nor such a literal of `Int`s. Each is typed
in the type phase (`inTypePhase`), a place by `typePlace`, any other element by
`check`, so that no error of a later phase stops it. -/
def intMisfit (prog : Program) {r : List Expr} (typePlace : Below Place Unit r)
    (check : Below Expr Ty r) : (es : List Expr) → sizeOf es ≤ sizeOf r → CheckM (Option Ty)
  | [], _ => pure none
  | e :: es, h => do
    let u ← inTypePhase (match e, h with
      | .place p, h => do
        typePlace p (by below_bound h)
        placeTy prog p
      | .list .int es', h => do
        pure ((← intMisfit prog typePlace check es' (by below_bound h)).getD .int)
      | e, h => check e (by below_bound h))
    if u == .int then intMisfit prog typePlace check es (by below_bound h) else pure (some u)
  termination_by es => sizeOf es

/-- Reads the elements `es` of such a literal of `Int`s, each by `check`,
as `Int`s passed `var`, a nested one's elements in turn, and gives what
each reads late. -/
def readIntElems (prog : Program) {r : List Expr} (check : Below Expr Ty r) :
    (es : List Expr) → sizeOf es ≤ sizeOf r → CheckM (List (List Place × Nat))
  | [], _ => pure []
  | e :: es, h => do
    let ks ← match e, h with
      | .list .int [], _ => pure []
      | .list .int es'@(_ :: _ :: _), h => readIntElems prog check es' (by below_bound h)
      | e, h => do
        expect .int (← check e (by below_bound h))
        let k ← mark
        pure [(← lateLocs prog e, k)]
    pure (ks ++ (← readIntElems prog check es (by below_bound h)))
  termination_by es => sizeOf es

/-- Rejects a literal `es` of `Int`s of any length but 1 as a call of fit
`fit` reports it (`rejectIntLiteral`): `intMisfit` types its elements and
`readIntElems` reads them, given the checks `typePlace` and `check`. It
rejects only in the instantiation phase. -/
def rejectIntElems (prog : Program) (fit : Fit) (es : List Expr)
    (typePlace : Below Place Unit es) (check : Below Expr Ty es) : CheckM Unit :=
  rejectIntLiteral prog fit (intMisfit prog typePlace check es (Nat.le_refl _))
    (readIntElems prog check es (Nat.le_refl _))

end MojoGrimoire.Check
