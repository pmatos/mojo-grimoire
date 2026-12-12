import MojoGrimoire.Check.Logic
import MojoGrimoire.Check.Ownership

/-!
The checking of a binary operation, for `MojoGrimoire.Check.checkExprAs`,
which passes the checks of its operands (#338).

A binary operation's misfit, found from its operands' forms, is reported
before they are read (`operandMisfit`), once they are typed; then its left
operand is checked, and its right one, as an argument of the operator's
method when it is one (`rightParamOf`), each read by reference where a
comparison takes it so (`byRef`), and the operation is typed
(`checkedBinaryTy`). The left operand of `and` and `or` is converted
with `__bool__` before the right operand is looked at, as the compiler
converts it (#357): a type that lacks `__bool__`, found from the left
operand's form once it is typed, a literal checked in full, and then its
test (`leftTest`), also before the right operand's missing `__bool__`.
The left operand is read by reference, and copied before its test as
checking it as a value would copy it (`copiedValue`). When both operands have the same struct type
(`sameTest`), the operator gives the one that decides, and the left one,
unless its `__bool__` takes a `var` or `deinit` `self`, is copied only
once the right one is checked, after the right one's own errors
(`copiedLate`), and so is a list on the left of `and` or `or` beside a
list, which inference leaves untested (#187); a `__bool__` of the wrong
number of operands comes before that copy (#231). A right literal that
holds a place whose value is not implicitly copyable and that fits the
type of a left operand that holds no such place is converted, and the method's `violatedConstraint`
comes before its elements are built (`convertedConstraint`). A right operand of another operator that is a call that
returns a reference, and that the operator does not take by reference,
is copied once the operation is typed, as an argument's result is: its
misfit comes first (#363). So are the places that a literal on the right
of such an operator copies, which the compiler converts to the type the
operator expects, and the copy of the left operand beside it, unless
the literal fits the left operand's type (`operandFit`): once the
literal's own expressions are typed (`typeB`), the operation's misfit
comes first. `+` and `*` read a list on their left by reference
(`readsSelf`, #188), and `+` takes the list on its right by `var`, so
its copy comes first, before a misfit, and so do the places that a
literal on its right copies, unless the literal does not fit the list's
type, which `+` converts it to (`literalFits`): then the misfit comes
first (#391). A literal on the left
of a comparison that holds a place whose value is not implicitly copyable
is built once both operands' own expressions are typed, as the compiler
builds it (`heldLeft`): one that the comparison does not convert, or that
does not fit, is checked in full before the misfit, so that its own
errors, its copies among them, come first. One that fits a `List[u]()`
on the right is converted, as it is beside any other operand that is no
open literal. A `Bool` compared with a literal
whose first element is an `Int`, a list, an array, a struct or `None` is a type mismatch,
before the literal's elements are built (`boolRhsMisfit`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error of the operator `op` on the operand `a` of type `ta`, found
from the type alone: a method that the type lacks. The inversion that
inference makes of a struct test's result lacks the `__invert__` of what
the test gives (#420); any other operand is `unaryMisfit`'s. -/
def unaryOperandMisfit (prog : Program) (op : UnOp) (_a : Expr) (ta : Option Ty) :
    Option CheckError :=
  match op with
  | .invert =>
    match ta with
    | some t => if invertible prog t then none else some (.missingMethod t "__invert__")
    | none => none
  | _ => unaryMisfit prog op ta

/-- The type of the result of the operator `op` on the operand `a` of type
`ta`: a method that the type lacks first, then `unaryTy`. The inversion
that inference makes of a struct test's result is the `__invert__` of
what the test gives (`invertTy`), so an `Int` gives an `Int`, a `Bool` a
`Bool`, and a struct its method's result, where a type without
`__invert__` is `missingMethod` (#420). -/
def methodUnaryTy (prog : Program) (op : UnOp) (_a : Expr) (ta : Ty) : Except CheckError Ty :=
  match op with
  | .invert => invertTy prog ta
  | _ =>
    match unaryMisfit prog op (some ta) with
    | some err => throw err
    | none => unaryTy op ta

/-- `unaryOperandMisfit` on an operand that is no test of a struct is the
misfit of its type, and `methodUnaryTy` then gives `unaryTy`'s result. -/
theorem methodUnaryTy_of_not_invert (prog : Program) (op : UnOp) (a : Expr) (ta : Ty)
    (h : op ≠ .invert) :
    methodUnaryTy prog op a ta =
      (match unaryMisfit prog op (some ta) with
        | some err => throw err
        | .none => unaryTy op ta) := by
  simp [methodUnaryTy]

/-- Checks both possible lifetimes of the hidden cells of a short-circuit
operation. The short path skips any cells that its right operand would
fill. The other path releases the left operand's cells, then checks the
right operand and its own explicit destructions. Only temporary cells
are joined here; the source checker keeps its ordinary operand state. -/
def checkLogicTemps (prog : Program) (op : BinOp) (lhs rhs : Expr) (pre post : List Place)
    (checkRight : CheckM Ty) : CheckM Ty := do
  let before ← get
  let ends := (pre ++ post ++ exprDrops rhs).map (fun p => (splitPlace p).1)
  if ends.isEmpty && !before.vars.any (isTempName ·.name) then return ← checkRight
  let skipped := tempsIn rhs
  let _ ← endDrops prog (post.filter (!skipped.contains ·) ++ pre) .noneType
  let short ← get
  set before
  let _ ← endDrops prog pre .noneType
  let t ← checkRight
  let after ← get
  let possible := match lhs with
    | .bool b => if b == (op == BinOp.or) then short else after
    | _ => joinStates after short
  let vars := List.zipWith (fun v j => if isTempName v.name || ends.contains v.name then j else v)
    after.vars possible.vars
  set { after with vars }
  pure t

/-- Supplies the right-operand lifetime check of an annotated logical
operation. An ordinary annotated operation releases its cells on
completion. The source form has no cells to release. -/
def checkBinaryTemps (prog : Program) (original : Expr)
    (check : Bool → (CheckM Ty → CheckM Ty) → CheckM Ty) : CheckM Ty := do
  let operands (op : BinOp) (a b : Expr) (pre post : List Place) := do
    if op == .and || op == .or then check false (checkLogicTemps prog op a b pre post)
    else endDrops prog (pre ++ post) (← finishGetterLoads prog [a, b] .getters (← check true id))
  match original with
  | .withDrops (.binary op a b) pre early post => operands op a b pre (early ++ post)
  | .binary op a b => operands op a b [] []
  | _ => check false id

/-- The error that the comparison `op` of `a` and `b` finds from the type
of `a` when `b`, a literal that holds a place whose value is not
implicitly copyable (`heldCopy`), fits that type (`operandFit`), `a`
holds no such place, and the comparison does not conform: the compiler converts the literal before it
builds its elements, and the method's `violatedConstraint` comes first,
so the error comes before the copies inside the literal (#338). -/
def convertedConstraint (prog : Program) (op : BinOp) (a b : Expr) :
    CheckM (Option CheckError) := do
  unless compares op do return none
  unless ← heldCopy prog b do return none
  if ← heldCopy prog a then return none
  let some t ← operandTy prog a | return none
  unless (← operandFit prog op b (some t)) == some (some true) do return none
  pure (seqMisfit op (some t) (some t))

/-- Reports `convertedConstraint` after the operands' own expressions are
typed, by `typeA` and `typeB`, and before the converted literal's elements
are built: the compiler builds neither, and the method's constraint comes
first (#338). -/
def conversionConstraint (prog : Program) (op : BinOp) (a b : Expr)
    (typeA typeB : CheckM Ty) : CheckM Unit := do
  rejectMisfit (← convertedConstraint prog op a b) (do discard typeA; discard typeB)

/-- How the comparison `op` builds its left operand `a`, a literal that
holds a place whose value is not implicitly copyable (`heldCopy`):
`true` when it is converted to the type of `b`, which is no open literal
(`operandFit`), and `false` when it is built on its own, beside an open
literal `b` or a known type of `b` that it is not converted to or does
not fit. `List[u]()` is a value of its type, so `a` is converted to it
too. The compiler types the operands' own expressions first, then builds
the literal, and reports its copies before the comparison's misfit. -/
def heldLeft (prog : Program) (op : BinOp) (a b : Expr) (typeA typeB : CheckM Ty) :
    CheckM (Option Bool) := do
  unless compares op do return none
  conversionConstraint prog op a b typeA typeB
  unless ← heldCopy prog a do return none
  if b matches .list .. && !emptyList b then return some false
  let some t ← operandTy prog b | return none
  pure (match ← operandFit prog op a (some t) true with
    | some (some true) => some true
    | some none => none
    | _ => some false)

/-- Whether the arithmetic operator `op` reads its left operand `a` by
reference, uncopied: `+` and `*` of a list, whose `__add__` and `__mul__`
take a `read` `self` (#188). -/
def readsSelf (prog : Program) (op : BinOp) (a : Expr) : CheckM Bool := do
  unless op == .add || op == .mul do return false
  pure ((← operandTy prog a) matches some (.list _))

/-- Whether the literal `e` has the shape that `Bool`'s initializers take
as an argument list: an integer literal, or a literal whose elements do
(#300). -/
def initializerLit : Expr → Bool
  | .list _ es => es.all initializerLit
  | e => intLiteral e

/-- Whether the literal `e`, of type `t`, initializes a `Bool` from its
elements: its own literals, nested to the depth of `t`'s arrays, hold at
the bottom only values of type `Bool`, as `[b]`, `[a[0]]` and `[x == 1]`,
or only integer literals, as `[1, 2]` and `[[1], [2]]`. `Bool` has no
initializer that takes them, `noMatchingInit` (#883). An element of
another type is a type mismatch instead: an `Int` that is no literal, a
list, a struct, or an array, as `[a]` with `a = [True]`, whose own
elements are no literal's. -/
def initializesBool : Ty → Expr → Bool
  | .array u _, .list _ es => es.all (initializesBool u)
  | .bool, _ => true
  | .int, e => intLiteral e
  | _, _ => false

/-- Whether a literal passed to `callee`'s parameter of type `t` in a call
of fit `fit` may be taken as the argument list of `Bool`'s initializers:
a `Bool` parameter of a function, a method or an initializer, but not an
element of an array literal with no written type (`literalCallee`), whose
elements are unified with its first one, nor an index. -/
def boolInitSite (fit : Fit) (callee : Name) (t : Ty) : Bool :=
  t == .bool && callee != literalCallee && !(fit matches .overload _)

/-- Whether a literal of elements `es` and type `u`, passed to `callee`'s
parameter of type `t` in a call of fit `fit`, is taken as the argument
list of `Bool`'s initializers: at such a site (`boolInitSite`), one whose
elements initialize a `Bool` (`initializesBool`). -/
def literalInit (fit : Fit) (callee : Name) (t : Ty) (es : List Expr) (u : Ty) : Bool :=
  boolInitSite fit callee t && u != .bool && initializesBool u (.list .unknown es)

/-- Rejects unless the literal of elements `es`, whose elements give it the
type `u`, fits `callee`'s parameter of type `t`, in a call of fit `fit`
(`expectArg`). One that initializes a `Bool` (`literalInit`) fits no
initializer of it, `noMatchingInit`, which comes as an implicit copy does,
after the misfits of every argument (`copyTier`), so only while copies are
checked. -/
def expectLiteralArg (fit : Fit) (callee : Name) (t : Ty) (es : List Expr) (u : Ty) :
    CheckM Unit := do
  if literalInit fit callee t es u then
    if (← get).copyChecks then throw (CheckError.noMatchingInit .bool)
  else expectArg fit t u

/-- A literal passed to a parameter of a type other than `Bool` fits it
as any argument does. -/
theorem expectLiteralArg_notBool (fit : Fit) (callee : Name) {t : Ty} (ht : t ≠ .bool)
    (es : List Expr) (u : Ty) : expectLiteralArg fit callee t es u = expectArg fit t u := by
  have h : (t == .bool) = false := by simpa using ht
  simp [expectLiteralArg, literalInit, boolInitSite, h]

/-- The misfit of a literal of elements `es` that holds an empty literal,
so has no type of its own, passed to `callee`'s parameter of type `t`, no
list nor array. One passed to a `Bool` that starts with an integer literal
and holds only integer literals and literals (`initializerLit`) is the
argument list of `Bool`'s initializers, which none matches,
`noMatchingInit`, as `[1, []]` and `[1, [1], []]`; any other is a type
mismatch, as `[[], 1]` and `[True, []]`. -/
def emptyMisfit (fit : Fit) (callee : Name) (t : Ty) : List Expr → CheckError
  | e :: es =>
    if boolInitSite fit callee t && intLiteral e && es.all initializerLit then
      .noMatchingInit .bool
    else fit.misfit (.typeMismatch t .unknown)
  | [] => fit.misfit (.typeMismatch t .unknown)

/-- Rejects a literal that holds an empty list and has no written type,
passed for a parameter of type `t`, once `typing` types its elements
(`emptyMisfit`). A literal that initializes a `Bool` steps aside while
copies are off, as in `expectLiteralArg`, so that a later misfit comes
first: `g([[1, []], [x]])` is a type mismatch. -/
def rejectEmpty (fit : Fit) (callee : Name) (t : Ty) (es : List Expr) (typing : CheckM Unit) :
    CheckM Ty := do
  let err := emptyMisfit fit callee t es
  if err == .noMatchingInit .bool && !(← get).copyChecks then pure t else rejectAfter typing err

/-- The misfit of the comparison `op` of `a`, a `Bool`, with `b`, a literal,
found before its elements are built, once their own expressions are
typed. A literal whose first element is an `Int`, a list, an array, a
struct or `None`, but no literal, is the method's argument `rhs`, which
the compiler cannot convert to a `Bool`, a type mismatch. One that holds
an empty literal has no type of its own, and is that type mismatch too,
but for one that starts with an integer literal and holds only integer
literals and literals, which `Bool`'s initializers take as an argument
list that none matches, `noMatchingInit` (`initializerLit`, #300). A
literal that holds no empty literal and starts with an integer literal, a
`Bool` or another literal keeps the model's class and waits for #165: the
compiler tries `Bool`'s initializers, and gives `noMatchingInit` for
`f >= [f, f]`. -/
def boolRhsMisfit (prog : Program) (op : BinOp) (a b : Expr) : CheckM (Option CheckError) := do
  let .list .unknown (e :: es) := b | return none
  unless compares op do return none
  unless (← operandTy prog a) == some .bool do return none
  if holdsEmpty b then
    pure (if intLiteral e && es.all initializerLit then some (.noMatchingInit .bool)
      else some (.typeMismatch .bool .unknown))
  else do
    unless !intLiteral e && !(e matches .list .unknown _) do return none
    pure (match ← operandTy prog e with
      | some .int | some (.list _) | some (.array ..) | some (.struct _) | some .noneType =>
        some (.typeMismatch .bool .unknown)
      | _ => none)

/-- Checks the binary operation `op` of the operands `a` and `b`, given the
checks that `checkExprAs` makes of them: `typeA` and `typeB` type each
(`typeArg`), `checkA` and `checkB` check each, by reference when they are
passed `true`, `ownA` types the own expressions of the elements of `a`
when it is a literal (`ownArgs`), and `argB` checks `b` as an argument of
the operator's method (`checkArg`). Once the left operand of a same-type
test is checked, a `__bool__` of the wrong number of operands is the
error, before the left operand's copy (`structMisfit`, #231). -/
def checkBinary (prog : Program) (op : BinOp) (a b : Expr) (typeA typeB : CheckM Ty)
    (checkA checkB : Bool → CheckM Ty) (ownA : CheckM Unit) (argB : Fit → Param → CheckM Unit)
    (rightTemps : CheckM Ty → CheckM Ty := id) :
    CheckM Ty := do
  let held ← heldLeft prog op a b typeA typeB
  let typing : CheckM Unit := if held.isSome then do ownA; let _ ← typeB else pure ()
  let logic := op == .and || op == .or
  let ownLeft : CheckM Ty :=
    if held == some false || logic && a matches .list .. then checkA false else typeA
  typedFirst typing do
    rejectMisfit (← leftLacks prog op a) (discard ownLeft)
    rejectMisfit ((← operandMisfit prog op a b) <|> (← boolRhsMisfit prog op a b))
      (do
        let s ← get
        let ta ← ownLeft
        leftTest prog op a ta false s (← get)
        let _ ← typeB)
    let right ← rightParamOf prog op a b
    let litB := !logic && b matches .list ..
    let s ← get
    let selfRead ← readsSelf prog op a
    let refA := selfRead || (← byRef prog op a b)
    let ownedB := selfRead && op == .add
    let ta ← checkA (logic || refA || litB)
    let sa ← get
    let defer ← if litB && (right ta).isNone then
        if ownedB then pure ((← literalFits (operandTy prog) ta b) == some false)
        else pure ((← operandFit prog op b (some ta)) != some (some true))
      else pure false
    let copyA ← if litB && !refA then copiedValue prog a else pure false
    if copyA && !defer then requireImplicitCopy prog ta
    let same := sameTest prog op a b ta
    let late := copiedLate prog same ta || logic && ta matches .list _
    let copied ← if logic then copiedValue prog a else pure false
    if same then if let some err := structMisfit prog (← get).resolved ta "__bool__" then throw err
    if copied && !late then requireImplicitCopy prog ta
    leftTest prog op a ta same s sa
    -- The complete type pass has already checked the other operand.
    -- A literal that decides the result contributes its own value.
    -- The short path still checks its cleanup, including unrelated drops.
    if sa.phase == .flow && logic && shortCircuit op a then return ← rightTemps (pure ta)
    let ka ← mark
    let rest (tb : Ty) (copyB : Bool) : CheckM Ty := do
      if copied && late then requireImplicitCopy prog ta
      leftConvention prog same ta
      let t ← checkedBinaryTy prog op a b ta tb ka (← mark)
      if copyB then requireImplicitCopy prog tb
      pure t
    rightTemps do
      match right ta with
      | some (fit, prm) => do argB fit prm; rest prm.ty false
      | none =>
        let r ← byRef prog op b a true
        if defer then
          typedFirst (discard typeB) (copyLast do
            if copyA then requireImplicitCopy prog ta
            rest (← checkB r) false)
        else
          let refB := !logic && !r && !ownedB && (← returnsRef prog b)
          rest (← checkB (r || refB)) refB

end MojoGrimoire.Check
