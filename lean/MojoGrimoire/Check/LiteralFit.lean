import MojoGrimoire.Check.ConstantOperand
import MojoGrimoire.Check.Fit

/-!
How literals, and the sources of `List[u](…)`, fit what is expected.

With one argument, `List[u](e)` copies the elements of a list or an array
of `u`, which can be copied (#103): `e` is passed by `ref`, as `len` takes
its list, and a mutable place passed so may be changed. `List[u](range(…))`,
when neither the program nor a variable in scope is named `range`, takes
one to three `Int`s, read as `read` arguments, and needs `u` to be `Int`;
any misfit is `noMatchingInit` (#121). Its errors come in the compiler's
order of passes: typing errors in any argument first, then the misfits of
`range`, then uses of uninitialized or invalidated values, then the
instantiation errors: a constant index out of an array's or an `Int`'s
range, in the order of the arguments, then a literal of `Int`s of the
wrong length, then a negative constant index of a `List`, which fails as a
call does. Between a literal and a constant index into an array the
compiler's order depends on the optimization level and is left undefined
(#331); the model follows `-O3`'s, which reports the index first whichever
of the two is written first (#339). Elsewhere a call of `range` produces
its own value (#239). A quoted literal is a value of its own literal
type, which converts to a `String` (#238).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The element type of a literal of `n` elements that has the expected type
`t`, which a call of fit `fit` initializes or converts it to. It rejects a
`t` that is not a list or an array of a valid type, as `valueAsType` when
a variable hides a name in it, as `unknownVariable` when it names a struct
that the program does not declare, and an array of another size. -/
def literalElem (prog : Program) (fit : Fit) (t : Ty) (n : Nat) : CheckM Ty := do
  let .ok u := elemOf t | throw (typeError prog t)
  unless declarableTy prog u true do throw (typeError prog t)
  if let .array _ k := t then
    unless k == n do throw (fit.misfit (CheckError.typeMismatch t (.array u n)))
  pure u

/-- Rejects unless a value of the type `t` is a source that `List[u](e)`
copies, through the initializer of `List` from any iterable: a list or an
array of `u`, which can be copied (#103), or a range of `u` (#239),
which only the instantiation rejects when its elements are no integers. Anything else fits no
initializer of `List[u]`. -/
def iterableFits (prog : Program) (u t : Ty) (misfit : CheckError) : CheckM Unit := do
  if (rangeType? t).any (·.elem == u) then
    if u matches .num (.int _) then return
    return ← instThrow (.violatedConstraint u "List")
  if let .listIter elem k := t then
    if k != .consuming && elem == u && copyingOf prog u != .none then return
  unless (elemOf t).toOption == some u && copyingOf prog t != .none do
    throw misfit

/-- Whether the literal `e` with no type expected is empty, or its first
element is such a literal: passed to `len`, it has no type (#341). -/
def emptyFirst : Expr → Bool
  | .list .unknown [] => true
  | .list .unknown (e :: _) => emptyFirst e
  | _ => false

/-- Whether the literal `e` is empty, or holds an empty literal at any
depth of its literals: it has no type of its own (#341). -/
def holdsEmpty : Expr → Bool
  | .list _ [] => true
  | .list _ es => es.attach.any fun ⟨e, _⟩ => holdsEmpty e
  | _ => false

/-- The type of a literal `[e₁, …, eₙ]` with no type expected that is the
argument of `List[u](…)`, given the type of each element, with the places
it is read from and when it was checked: an array of the type of `e₁`. The
compiler infers that type while it looks for an initializer, so a literal
with no elements, or an element whose type differs from the first, also
inside a nested literal, fits no initializer of `List[u]` (#103). A call
returning nothing has the valid element type `None`. Literal elements
give `String`, whatever their text (`textual`, #238). For `[g()]` with
such a call, `iterableFits` rejects the resulting array as a source of
`List[Int]` (#141).
The elements `es` are read like call arguments: a nested literal reads
its places after the later elements are evaluated, but before a direct
transfer among them moves a place (#759). -/
def iterableLiteralTy (prog : Program) (misfit : CheckError) (es : List Expr) (ts : List (Ty × List Place × Nat)) :
    CheckM Ty := do
  let some (t, _) := ts.head? | throw misfit
  let t := textual t
  unless declarableTy prog t do throw (typeError prog (.array t ts.length))
  unless ts.all (textual ·.1 == t) do throw misfit
  recheckArgs prog es (ts.map (·.2))
  pure (.array t ts.length)

/-- Whether the expression `e` is a call or a method call, also one with
releases around it (`withDrops`). -/
def callForm : Expr → Bool
  | .call .. | .method .. => true
  | .withDrops e _ _ _ => callForm e
  | _ => false

/-- What reading the arguments of the standard library's `range` finds of
the instantiation phase's errors, which the model reports in this order
(#121, #331, #339):
`index`, the first constant index out of an array's or an `Int`'s range;
`literal`, a nested literal of `Int`s of the wrong length, which fails when
the call is instantiated. `reads` gives the late locations of each operand
read without an error, with its mark. Literal elements keep their own
places in that order. -/
structure RangeArgs where
  literal : Bool := false
  index : Option CheckError := none
  reads : List (List Place × Nat) := []

/-- What the arguments `r` and then `s` find. -/
def RangeArgs.append (r s : RangeArgs) : RangeArgs :=
  ⟨r.literal || s.literal, r.index <|> s.index, r.reads ++ s.reads⟩

/-- The bounds of a constant index are checked at instantiation. An
array or integer has a fixed length. A negative list index fails as a
call does. A range computes an element without accessing storage, so
even a negative index is valid (#239). An array takes no operation on indices of constants. A constant index is
a number that is written (`writtenSum?`), so `//` on two of `Int` is computed as the program runs (#2505). -/
def checkConstantIndex (prog : Program) (p : Place) (i : Expr) (base : Option Ty) : CheckM Unit := do
  if (base.bind rangeType?).isSome then return
  if holdsFolded i && constantOperand i then
    if (← base.elim (placeTy prog p) pure) matches .array .. then throw (CheckError.valueAsType "__mlir_op")
  let some k := (writtenSum? i).map wrap | return
  let t ← base.elim (placeTy prog p) pure
  let n := fixedLength t
  if k < 0 then
    let err := CheckError.negativeIndex (.index p i)
    if n.isSome then instThrow err else instRecord (.fail err)
  if let some n := n then
    if n ≤ k then instThrow (CheckError.constantIndexOutOfBounds (.index p i))

/-- The elements of a literal `[e₁, …, eₙ]`, `n ≠ 1`, typed `Int`, as
inference types one where an `Int` is expected (#153, #154). -/
def wrongIntLiteral : Expr → Option (List Expr)
  | .list .int es => if es.length == 1 then none else some es
  | _ => none

/-- Runs `x`, the check of what was typed ahead, its literals `matched` with their types or not (#2474). -/
def typedAhead {α : Type} (matched : Bool) (x : CheckM α) : CheckM α :=
  withFlag (·.ahead) ({ · with ahead := · }) true <|
    withFlag (·.matched) ({ · with matched := · }) matched x

/-- Rejects a `wrongIntLiteral` as a call of fit `fit` reports it. The
compiler types its elements before it reads any: `misfit` types each in
the type phase (`inTypePhase`), and gives the type of the first that is no `Int`, nor
such a literal of `Int`s, a type mismatch. Otherwise, in the state it
started from, `reads` reads them, and the compiler then fails SIMD's
constraint of one element, `noMatchingInit`: by an initializer of `t` of
`t`, and else of `Int`, also for a method or an operator with several
overloads, since the literal fits the one that takes an `Int` and fails
only once it is chosen (#169). That failure is instantiation's, which
the type phase skips: there the literal passes once its elements are
typed. Nor are they typed again where the literal was `matched` before (#2474). -/
def rejectIntLiteral (prog : Program) (fit : Fit) (misfit : CheckM (Option Ty))
    (reads : CheckM (List (List Place × Nat))) : CheckM Unit := do
  let s ← get
  unless s.matched do
    if let some u ← misfit then throw (fit.misfit (CheckError.typeMismatch .int u))
  if s.phase == .type then return
  set s
  recheckLocs prog (← typedAhead true reads)
  instThrow (if fit matches .overload _ then CheckError.noMatchingInit .int
    else fit.misfit (CheckError.noMatchingInit .int))

end MojoGrimoire.Check
