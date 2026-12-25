import MojoGrimoire.Parse.ForeignTexts
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.NamedBraces
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Core.Chain
import MojoGrimoire.Parse.UnsettledArguments
import MojoGrimoire.Check.Compare
import MojoGrimoire.Check.String

/-!
The types that inference expects of literals, and of one compared
with an array or a list (#166).

A literal compared with an array or a list is converted to that operand's
type, as the checker's `MojoGrimoire.Check.literalFits` decides from the
forms of its elements. Inference infers the literal once, with no type
expected, so that an operator or a call of a struct in it is a call of
the method it calls, and finds the fit from the forms of what results,
as the checker finds it from the same forms (`TyEnv.leafTy`). A literal
that fits then takes that type: inference gives each literal in it the
type expected of it (`TyEnv.retype`), as if it had expected
that type from the start, without inferring the rest of it again.
A comparison with a literal that holds a place whose value is not
implicitly copyable keeps the expectations it had
(`TyEnv.heldCopy`), as the checker keeps its checks, unless its fit
decides its order. A literal passed to a `mut` or `ref` parameter
that became an `Int` is put back in a literal, so that it stays a
temporary (`literalArg`).

Fresh inference and retyping share literal formation (`literalResult`):
each supplies its own recursive conversion of the elements, while the
element type, the form and the result type are chosen here once.

A literal compared with an array or a list is expected to have
that operand's type, as the argument of its comparison method, when it
fits it (`MojoGrimoire.Check.literalFits`): on the right, of the left
operand, and on the left, of a right operand that is no literal and
whose comparison conforms, and beside a literal that has a type
of its own, such as `List[u]()`, of that type. A comparison with a
literal that holds a place whose value is not implicitly copyable keeps
the expectations that the checker's fit gives it
(`MojoGrimoire.Check.keepsBefore`, #338): such a literal on the left
that fits is converted, also beside `List[u]()`, and one on the right,
beside an operand that is no literal, that does not fit keeps no type.
Beside a literal on the left, whose type is an array, the right one is
expected to have none either way.
The right operand of `==` or `!=` whose left operand is a list is
expected to have the list's type unless it does not fit it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of an open literal that is expected to have the type `t`: `t`
itself when it is a list or an array, whose size the checker compares with
the literal's length, and otherwise `unknown`, which the elements decide. -/
def openLiteralTy : Ty → Ty
  | t@(.list _) | t@(.array ..) => t
  | _ => .unknown

/-- The type that the elements of a literal of type `t` are expected to
have. -/
def elemExpected (t : Ty) : Ty := (elemOf t).toOption.getD .unknown

/-- Whether the expression `e` is made only of literals and operators, so
that it reads no place and calls nothing: a literal `[e]` of type `Int`
that holds one is kept, so that the checker does not compute an index
from it, as Mojo does not; any other is replaced by `e`, except on the
left of an operator (`TyEnv.binary`). -/
def foldable : Expr → Bool
  | .int _ | .num _ | .bool _ => true
  | .unary _ a => foldable a
  | .binary _ a b => foldable a && foldable b
  | .list .int [a] => foldable a
  | _ => false

/-- Whether `e` is an element of a list, `p[i]`: a literal `[e]` of type
`Int` that holds one is kept too. It is a new value, built when its
operation loads its operands, which copies the element then, as Mojo does
(#1582): a late getter that changes the list later in the operation does
not invalidate it. -/
def listElement : Expr → Bool
  | .place (.index _ _) => true
  | _ => false

/-- The index `i` of a place, once inferred. A literal of one `Int` that
holds an element of a list (`listElement`) becomes that element there, as
any other singleton does: an index is part of its place, located when the
place is, so the literal is not built later in the operation. -/
def placeIndex : Expr → Expr
  | .list .int [e] => if listElement e then e else .list .int [e]
  | i => i

/-- Whether an element may be one of a literal whose view shows elements of
type `u`, where `own` is its type with none expected of it, and `t` with `u`
expected: it has that type, or is a string literal where a `String` is
shown. No element is converted to a struct or a list, so a literal of
literals shows no lists (#1225). -/
def showable (u : Ty) (own t : Option Ty) : Bool :=
  match u with
  | .list _ | .struct _ => own == some u
  | u => t == some u || u == .string && t matches some (.str _)

/-- The inferred value `r` of the raw `raw`, bound to a variable of the type
`t`: no variable shows a literal, which would have no initializer of the
view, as an argument does (#1225). -/
def boundLiteral (t : Ty) (raw : Expr) (r : Expr × Option Ty) : Expr × Option Ty :=
  match t, raw, r.1 with
  | .listIter _ (.view _), .list .., .method (.deref _ (.list _ es)) .. => (.call tupleCall es, none)
  | .listIter _ (.view _), .list .., .list _ es => (.call tupleCall es, none)
  | _, _, _ => r

/-- Forms a literal of annotation `written`, with type `expected` expected
of it, and gives its inferred type. `elements` converts its elements in
order under the supplied element expectation, preserving their count.
It is called once, but for a view. Fresh inference and retyping differ only in that
conversion; the literal's annotation and result type follow the same rules.
An open singleton expected as `Int` becomes its element when that element
is an `Int`, unless it is `foldable` or a `listElement`. Explicit
annotations take precedence. A singleton expected as another number type
is its element when that is a constant; any other keeps the type, for the
walk of the subset to find (#1331). With nothing expected, the elements
merge to one type (`mergedElems`). Where a view is expected, a literal whose
elements fit it is a list that lives as long as the view of it (#1225).
Where a vector is expected, a literal of as many elements as it has lanes
makes it (#1813). -/
def literalResult (written expected : Ty) (elements : Ty → List (Expr × Option Ty)) :
    Expr × Option Ty :=
  if let (.unknown, .listIter u (.view a)) := (written, expected) then
    let es := elements u
    if a != .changing && !es.isEmpty && ((elements .unknown).zip es).all (fun (o, e) => showable u o.2 e.2) then
      (.method (.deref "$refWhole" (.list (.list u) (es.map (·.1)))) wholeSlice [],
        some (.listIter u (.view .inferred)))
    else (.list .unknown (es.map (·.1)), none)
  else if let (.unknown, some v) := (written, expected.lanes?) then
    let es := elements (.num v.lane)
    if es.length != v.length || es.any (·.1 matches .list ..) then vectorOfLanes v es
    else vectorCall { fn := "lanes", self := v } (es.map (·.1))
  else
  let intExpected := written == .unknown && expected == .int
  let numExpected := written == .unknown && expected.isNum
  let t := if written == .unknown then openLiteralTy expected else written
  let es := elements (if numExpected then expected else elemExpected t)
  if intExpected then
    match es with
    | [(e, te)] =>
      if te == some .int then (if foldable e || listElement e then .list .int [e] else e, some .int)
      else (.list .unknown [e], te.map (.array · 1))
    | es => (.list .int (es.map (·.1)), some .int)
  else if let (true, [(e, te)]) := (numExpected && es.head?.any (·.2 == some expected), es) then
    (if e matches .num _ then e else .list expected [e], te)
  else
    let es := if t == .unknown then (mergedElems es).map unsettledElement else es
    let t' := match t, es.head?.bind (·.2) with
      | .unknown, some u => .array (textual u) es.length
      | t, _ => t
    (.list t (es.map (·.1)), if t' == .unknown then none else some t')

/-- The result of a range constructor. No result type follows from an
invalid arity, including when a later expression uses its result. -/
def TyEnv.rangeResult (env : TyEnv) (n : Nat) (elem : Ty) : Option Ty :=
  if rangeArity n then some (RangeType.ofArity n elem).ty else env.invalidRange

/-- Iterator calls preserve the missing result of a malformed range.
This keeps a later use from hiding the argument's own error. -/
def TyEnv.iterationType (env : TyEnv) (f : Name) : List (Option Ty) → Option Ty
  | [some t] => if some t == env.invalidRange then env.invalidRange else iterationResult f t
  | ts =>
    if ts.any (fun t => (t.bind rangeType?).isSome || (t.isSome && t == env.invalidRange))
    then env.invalidRange else none

/-- A malformed range call cannot supply a receiver. This includes
named constructors and iterator methods with the wrong argument
count. Retain the failed call's mark through a chain of methods. -/
def TyEnv.methodResult (env : TyEnv) (receiver : Option Ty) (sig : Option Signature)
    (n : Nat) : Option Ty := do
  if receiver.isSome && receiver == env.invalidRange then return ← receiver
  let s ← sig
  if s.params.length != n && (receiver.bind rangeType?).isSome then return ← env.invalidRange
  return s.result

mutual
/-- The type of the operand `e` that its form gives, once inference has
made an operator or a call of a struct a call of its method: what
`MojoGrimoire.Check.literalFits` needs of the elements of a literal
compared with an array or a list. It follows the checker's
`MojoGrimoire.Check.operandTy`, so that both find the same fit: a call
of a name that a variable hides, and a call that the program does not
declare, apart from `String` and its methods, `len`, `range`, `iter`
and `next`, have none. -/
def TyEnv.leafTy (prog : Program) (env : TyEnv) : Expr → Option Ty
  | .funRef f => (findFun prog f).map (funTy prog)
  | .callValue (.fn _ r _) _ _ => some r
  | .int _ => some .int
  | .num x => some (.num x.ty)
  | .bool _ => some .bool
  | .str s => some (.str s)
  | .place p | .copy p | .transfer p => env.placeTy prog p
  | .call f args =>
    if (env.lookup f).isSome then none
    else if builtinRange prog f then env.rangeResult args.length (rangeElement prog env args)
    else if builtinIteration prog f then
      env.iterationType f (args.attach.map fun ⟨a, _⟩ => env.leafTy prog a)
    else declaredResult prog f
  | .method p m args =>
    let receiver := env.placeTy prog p
    let sig := receiver.bind fun t =>
      (methodSig prog t (sizedMethodName prog receiver m) args.length).toOption
    env.methodResult receiver sig args.length
  | .unary .invert a => (env.leafTy prog a).bind fun t => (invertTy prog t).toOption
  | .unary op a => (foldUnary op a (env.leafTy prog a)).2
  | .binary op a b =>
    if op == .and || op == .or then
      decidingTy (env.leafTy prog a) (env.leafTy prog b) <|> some .bool
    else some (binaryResult op (env.leafTy prog a))
  | .listInit u _ => some (.list u)
  | .withDrops e _ _ _ => env.leafTy prog e
  | _ => none

/-- The type of a range element follows the first bound, through open
literals. A Boolean range has this type before its numeric constraint
is checked at instantiation (#1029). A literal of a float first gives a
`Float64`. -/
def rangeElement (prog : Program) (env : TyEnv) : List Expr → Ty
  | .list .unknown es :: _ | .list .int es :: _ => rangeElement prog env es
  | e :: _ => Id.run do
    -- Skip nested range bounds. Other calls, including next(r),
    -- can give a Boolean and need their usual result type.
    if let .call f _ := e then
      if builtinRange prog f then return .int
    return ((env.leafTy prog e).filter fun t => t == .bool || t.isNum).getD .int
  | [] => .int
end

/-- A search of a List accepts a stop of type `None`. Only the prelude
literal can be omitted. An expression of this type has to run. -/
def TyEnv.indexCall (prog : Program) (env : TyEnv) (p : Place) (args : List Expr) : Expr :=
  match args with
  | [e, start, .place (.var "None")] =>
    .method p "index" (if (env.lookup "None").isNone then [e, start] else args)
  | [_, _, stop] =>
    let isNone := env.leafTy prog stop == some .noneType ||
      ((stop matches .call "print" _) && builtinPrint prog && (env.lookup "print").isNone)
    .method p (if isNone then "index$none" else "index") args
  | _ => .method p "index" args

/-- Whether the literal `lit`, once inferred with no type expected, so
that its operators and calls are those of the methods they call, fits
the type `t`, as the elements' forms give it
(`MojoGrimoire.Check.literalFits`). -/
def TyEnv.literalFit (prog : Program) (env : TyEnv) (t : Ty) (lit : Expr) :
    Option Bool :=
  (literalFits (m := Id) (fun e => env.leafTy prog e) t lit).run

/-- Whether the literal `e` holds, at any depth, a place whose value is not
implicitly copyable, as the checker's `MojoGrimoire.Check.heldCopy` finds
it: a comparison with one keeps the expectations it had before #166,
unless its fit decides its order (#338). -/
def TyEnv.heldCopy (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  e matches .list .. &&
    (literalPlaces e).any fun p => (env.placeTy prog p).any (copyingOf prog · != .implicit)

/-- Whether the comparison `op` converts a literal, on the left when
`left` holds, to the type `t` of the other operand, when it is known
(`MojoGrimoire.Check.convertsTo`). -/
def converts (op : BinOp) (t : Option Ty) (left := false) : Bool :=
  compares op && t.any (convertsTo op · left)

mutual
/-- The literal `e`, inferred with no type expected, once it is expected
to have the type `exp`, and its type: what inferring it with `exp`
expected gives, as `inferExpr` types a literal, since nothing but a
literal depends on the type expected of it. Any other expression stays,
with the type its form gives (`TyEnv.leafTy`). -/
def TyEnv.retype (prog : Program) (env : TyEnv) (exp : Ty) : Expr → Expr × Option Ty
  | .list .unknown es =>
    literalResult .unknown exp (fun u => env.retypeList prog u es)
  | e => given exp (e, env.leafTy prog e)

/-- Each of the expressions `es`, inferred with no type expected, once it
is expected to have the type `u` (`TyEnv.retype`). -/
def TyEnv.retypeList (prog : Program) (env : TyEnv) (u : Ty) :
    List Expr → List (Expr × Option Ty)
  | [] => []
  | e :: es => env.retype prog u e :: env.retypeList prog u es
end

/-- The argument `e` of `List[u](e)`. A literal whose first element is a `u` has
elements of that type, so a literal after it, `[x]`, makes one `u` as it does
where a `u` is expected. -/
def TyEnv.nestedInList (prog : Program) (env : TyEnv) (u : Ty) (e : Expr) : Expr :=
  match e with
  | .list .unknown (x :: es) =>
    if !(x matches .list ..) && es.any (· matches .list ..) && env.leafTy prog x == some u &&
        env.literalFit prog (.list u) e == some true then (env.retype prog (.list u) e).1 else e
  | _ => e

/-- The arguments `as` of a call, the one argument of `List[u](…)` and of `__init__`
on a list of the elements `init` borrowed (`borrowedTransfer`). -/
def TyEnv.listSource (prog : Program) (env : TyEnv) (init : Option Ty) (as : List Expr) : List Expr :=
  match init, as with
  | some u, [a] => [borrowedTransfer (env.nestedInList prog u a)]
  | _, as => as

/-- A nested literal passed to the built-in `print` or `String`. The first element
supplies the type for the others at each depth, even for an empty
literal (#1158). A misfit stays open. When a conversion to `Bool` is
undecided, leave a nonempty argument as it was. With an empty literal,
the context distinguishes an unresolved element from a `Bool`
initializer (`MojoGrimoire.Check.emptyMisfit`). A method of a value
named without a call (`MojoGrimoire.Check.boundMethod?`) leaves the pack unresolved too. Braces with
names are no value that can be printed (#1810). -/
def TyEnv.printArg (prog : Program) (env : TyEnv) (arg : Expr × Option Ty) : Expr :=
  match shownForeign arg with
  | (e@(.place (.field p m)), _) =>
    let t : Option Ty := if let .deref _ (.str s) := p then some (.str s) else env.placeTy prog p
    if t.any fun t => (boundMethod? prog t m).isSome then
      -- The argument pack is unresolved. Keep its receiver as the
      -- sole operand for own-expression errors, including subscripts.
      .list (.struct "$unresolvedMethod") [.place p]
    else e
  | (e@(.list .unknown es), some t) =>
    if es.any namesSeveral then .call chainMisfit [] else
    if !holdsLiteral e then e else
    match env.literalFit prog t e with
    | some false => e
    | none => if holdsEmpty e then (env.retype prog t e).1 else e
    | some true => (env.retype prog t e).1
  -- `.c` has no type to be a member of, and is no value of the pack.
  | (e, _) => if startsExpected e then .call chainMisfit [] else match e with
    | .call _ es => if isUntypedBraces e then .call chainMisfit es else e
    | e => e

/-- The literal `lit`, inferred with no type expected, and its type, once
it is compared by `op` with an operand of type `t`, on the left when
`left` holds. It takes `t` when the comparison converts a literal to it
and it fits `t` (`TyEnv.literalFit`), and on the right of `==` or `!=`
of a list also when its fit is not known, as the argument of the list's
`__eq__` or `__ne__` (#185); otherwise its elements decide its type
(#166). -/
def TyEnv.compared (prog : Program) (env : TyEnv) (op : BinOp) (t : Option Ty) (left : Bool)
    (lit : Expr × Option Ty) : Expr × Option Ty :=
  match t with
  | some t =>
    let fit := env.literalFit prog t lit.1
    if converts op (some t) left && fit == some true ||
        !left && (op == .eq || op == .ne) && t matches .list _ && fit != some false then
      env.retype prog t lit.1
    else lit
  | none => lit

/-- The literal passed to `len` whose first element inference gave the form
and the type `first`, and whose `n` other elements `rest` infers, given
the types expected of them: an `Array[t, n + 1]` of the first's type `t`,
each other element expected to have `t`; with no such type, as of an
empty literal, it stays open, and nothing is expected of them (#341). -/
def lenConverted (first : Expr × Option Ty) (n : Nat)
    (rest : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  match first with
  | (e, some t) =>
    let u := Ty.array t (n + 1)
    (.list u (e :: (rest (List.replicate n t)).map (·.1)), some u)
  | (e, none) => (.list .unknown (e :: (rest []).map (·.1)), none)

/-- The argument that inference gave a literal passed to the parameter
`prm`, given the literal's inferred form `a'`: an `Int` that the literal
became is put back in a literal when `prm` is `mut` or `ref`, so that it
stays a temporary. Callers pass only the form of a literal. -/
def literalArg (prm : Param) (a' : Expr) : Expr :=
  if prm.keepsPlace && !(a' matches .list ..) then .list .int [a']
  else a'

/-- The argument `i'` that inference gave the argument `i` passed to the
parameter `prm`, such as the index of a struct's subscript for its
getter's: a literal stays one when it is passed `mut` or `ref`
(`literalArg`). -/
def indexArg (prm : Option Param) (i i' : Expr) : Expr :=
  match prm with
  | some p => if i matches .list .unknown _ then literalArg p i' else i'
  | none => i'

/-- The arguments `args` of a list method, written `raw`, where one that
was written `[e]` and became its `Int` element `e` is a literal again when
`e` is a place or a call that returns a reference (`isRef`), and an
argument holds a subscript read late: the two are read in turn
(`MojoGrimoire.Interp.listArgRank`, #1430). -/
def literalsInTurn (prog : Program) (isRef : Expr → Bool) (raw args : List Expr) : List Expr :=
  if args.any (getterOperand prog) then
    List.zipWith (fun r a =>
      if (r matches .list .unknown [_]) && ((a matches .place _) || isRef a)
      then .list .int [a] else a) raw args
  else args

end MojoGrimoire.Parse
