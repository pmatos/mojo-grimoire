import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Check.Methods

/-!
The comparisons of arrays and of lists, and the misfits of a binary
operator found from the types of its operands (#166, #185).

Two arrays compare with `<`, `<=`, `>`, `>=`, `==` and `!=`, which `Array`
declares, and two lists with `==` and `!=`, which `List` declares, when
they have the same type and their element type conforms to `Comparable`,
or for `==` and `!=` to `Equatable`: `Int`, `Bool`, `String`, arrays of them
and, for `==` and `!=`, lists of them (`seqCompare`). Each operand is passed
by reference, as these methods take a `read` argument: a place is read,
uncopied (`byRef`). Another type is a type mismatch, found from the
operands' types, as an `Int` or a `Bool` compared with an array or a list
is; an element type that does not conform, `None` or, to order them, a
list, is the compiler's "violated constraint", `violatedConstraint`,
found the same way. A list has no order: it lacks the methods
(`missingMethod`).

A literal operand is converted to the type of the other operand, element
by element, as a call converts its argument (#166, #185): a literal on
the right to the type of the left operand, and one on the left to the
type of the right operand, unless that is a literal too or its
comparison does not conform (`convertsTo`, `literalFits`, `operandFit`).
Inference gives a literal that fits that type, and the checker checks
one on the right against the parameter of the method (`rightParam`). One
that does not fit is a type mismatch, found before the elements are
built. `List[u]()` has the type `List[u]`, so a literal beside it is
converted to that type too, and the parser also gives that form to an
empty list that inference types, which the compiler treats alike. A
comparison keeps the checks it had before #166 (`keepsBefore`) only when
an operand is a literal that holds a place whose value is not implicitly
copyable, unless that conversion decides its order (#338): one on the
left that fits a right operand that is no literal, or is `List[u]()`, is
converted, and its copy comes as its elements are built; one on the
right that does not fit is a type mismatch, and one that fits an array
whose comparison does not conform is the method's `violatedConstraint`,
both found before its elements are built. A literal on the left that
holds an inner literal of another length than one where an `Int` is
expected is converted too, and its constraint fails when the call is
instantiated. An element type that holds a struct waits for sequence
comparisons of structs (#166). A literal that would initialize a `Bool` leaves
its fit to `MojoGrimoire.Check.boolConversion` (#165).
A list of structs compared with an empty literal, `List[P]() == []`, is
a type mismatch where the compiler gives `violatedConstraint` (#166).
So is a `Bool` compared with one, in the type phase (`boolLiteralMisfit`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error of the operator `op` that the types `ta` and `tb` of its
operands give, when they are known: the method that the left operand's
type lacks, or, for `and` and `or`, `__bool__` that the right one's
lacks, then the misfit of a comparison of arrays or lists (`seqMisfit`). -/
def binaryMisfit (prog : Program) (op : BinOp) (ta tb : Option Ty) : Option CheckError :=
  lacks prog (binaryMethod op) ta <|>
    (if op == .and || op == .or then lacks prog (binaryMethod op) tb else none) <|>
    seqMisfit op ta tb

/-- Whether the comparison `op` converts a literal operand to the type `t`
of its other operand: an array whose comparison is modelled
(`seqCompare`), or a list for `==` and `!=`, the methods a list declares.
A list compared with `<`, which it lacks, converts no literal. A literal
on the left, when `left` holds, is converted only when the comparison of
`t` also conforms: beside an array of lists ordered, it keeps its own
type, and the right operand is converted to it. -/
def convertsTo (op : BinOp) (t : Ty) (left : Bool := false) : Bool :=
  (if left then seqCompare op t == some true else (seqCompare op t).isSome) &&
    (t matches .array .. || op == .eq || op == .ne)

mutual
/-- Whether the literal `e` fits the type `t`, as the compiler converts a
literal compared with an array or a list to that operand's type, element
by element, as a call converts its argument (#166): an array of `n`
elements of `u` takes `n` elements that each fit `u`, a list of `u` any
number of them, and a number any number of elements that fit it (#103), its
length checked later (#170). An integer literal fits each number type. Other operands fit as `implicitlyFits` says, from the type
`leafTy` gives (#238), and so does a literal that has a type, such as `List[u]()` or one
that inference typed. A literal fits no other type, but one that would
initialize a `Bool` is left to `MojoGrimoire.Check.boolConversion` (#165),
and an operand whose type `leafTy` does not give is unknown: both are `none`. An inner literal of another
length than one where an `Int` is expected fits as the compiler types it,
so that the comparison converts it and its constraint fails when the call
is instantiated. -/
def literalFits {m : Type → Type} [Monad m] (leafTy : Expr → m (Option Ty))
    (t : Ty) : Expr → m (Option Bool)
  | .list .unknown es => match t with
    | .array u n => if es.length == n then elemsFit leafTy u es else pure (some false)
    | .list u => elemsFit leafTy u es
    | .num _ => elemsFit leafTy t es
    | .bool => pure none
    | _ => pure (some false)
  | .list u _ => pure (some (u == t))
  | .int _ => pure (some t.isNum)
  | e => do pure ((← leafTy e).map (implicitlyFits · t))

/-- Whether each of the elements `es` fits the type `u` (`literalFits`):
`some false` when one does not, `none` when one is not known. -/
def elemsFit {m : Type → Type} [Monad m] (leafTy : Expr → m (Option Ty))
    (u : Ty) : List Expr → m (Option Bool)
  | [] => pure (some true)
  | e :: es => do
    let r ← literalFits leafTy u e
    let rs ← elemsFit leafTy u es
    pure (match r, rs with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none)
end

/-- The type that inference gave the literal `e`; none for any other
expression. -/
def literalTy : Expr → Option Ty
  | .list u _ => some u
  | _ => none

/-- Whether the expression `e` is a literal that holds a literal. -/
def holdsLiteral : Expr → Bool
  | .list _ es => es.any (· matches .list ..)
  | _ => false

/-- How the literal operand `e` of the comparison `op`, on the left when
`left` holds, fits the type `t` of its other operand, once the operands'
forms give it (`literalFits`, from `operandTy`); `none` when `e` is no
literal or the comparison converts none to `t` (`convertsTo`). -/
def operandFit (prog : Program) (op : BinOp) (e : Expr) (t : Option Ty) (left := false) :
    CheckM (Option (Option Bool)) := do
  match e, t with
  | .list .., some t =>
    if compares op && convertsTo op t left then pure (some (← literalFits (operandTy prog) t e))
    else pure none
  | _, _ => pure none

/-- The type that the operand `e` of the comparison `op` has, from its
form `te`, once a literal is converted to the type `t` of the other
operand (`operandFit`): `t` when it fits, and none when its fit is not
known, so that no misfit is found from it. -/
def fitTy (fit : Option (Option Bool)) (t te : Option Ty) : Option Ty :=
  match fit with
  | some (some true) => t
  | some none => none
  | _ => te

mutual
/-- The places that the literal `e` holds, in order, also in a literal it
holds. -/
def literalPlaces : Expr → List Place
  | .list _ es => placesOf es
  | .place p => [p]
  | _ => []

/-- The places that the expressions `es` are or hold (`literalPlaces`). -/
def placesOf : List Expr → List Place
  | [] => []
  | e :: es => literalPlaces e ++ placesOf es
end

/-- Whether the literal `e` holds, at any depth, a place whose value is not
implicitly copyable (`literalPlaces`). -/
def heldCopy (prog : Program) (e : Expr) : CheckM Bool := do
  unless e matches .list .. do return false
  for p in literalPlaces e do
    if let some t ← operandTy prog (.place p) then
      if copyingOf prog t != .implicit then return true
  pure false

/-- Whether the expression `e` is an empty list built by `List[u]()`, which
the parser gives as a literal of its type; inference gives that form to
an empty literal it types as a list, too. -/
def emptyList : Expr → Bool
  | .list (.list _) [] => true
  | _ => false

/-- Whether the comparison `op` of `a` and `b` keeps the checks it had
before #166 (`Before`): a literal operand that holds a place whose value
is not implicitly copyable keeps them (`heldCopy`), but for the
conversions that decide the order of its errors (#338). Such a literal
on the left that fits the type of the right operand (`operandFit`) is
converted, also beside `List[u]()`, and the place is copied as its
elements are built. One on the right that does not fit the type of a
left operand that holds no such place is a type mismatch, before its
elements are built. `List[u]()` and an empty list that inference types
as one are ordinary operands of type `List[u]`: a literal beside them
is converted to it as any literal is. -/
def keepsBefore (prog : Program) (op : BinOp) (a b : Expr) : CheckM Bool := do
  if !compares op then return false
  if ← heldCopy prog a then
    if b matches .list .. && !emptyList b then return true
    return (← operandFit prog op a (← operandTy prog b) true) != some (some true)
  unless ← heldCopy prog b do return false
  return (← operandFit prog op b (← operandTy prog a)) != some (some false)

/-- Whether the operand `e` is a binary operation, under the drops that
the elaborator adds: in an operand of struct type, a nested test of `and`
or `or`, never a place nor a call. -/
def nestedTest : Expr → Bool
  | .binary .. => true
  | .withDrops e _ _ _ => nestedTest e
  | _ => false

/-- The type of the operand `e` of `and` or `or` found by `formTy`, as far
as the operator's misfit needs it (`binaryMisfit`): a type that lacks
`__bool__`, such as a struct without it, an array or `None`, and else
`none`. A nested test gives such a type only when both of its operands
give it, so its operand that is no test is asked first: when that gives
none, `lackingTy` gives none at once, and `formTy` does not go down the
whole test, which at each level of a chain would go down the rest of
it. -/
def lackingTy (prog : Program) (formTy : Expr → CheckM (Option Ty)) (e : Expr) :
    CheckM (Option Ty) := do
  unless ← candidate e do return none
  pure (lacking (← formTy e))
where
  /-- The type `t` when it lacks `__bool__`. -/
  lacking (t : Option Ty) : Option Ty := if (lacks prog "__bool__" t).isSome then t else none
  /-- Whether the form of `e` may give a type that lacks `__bool__`. -/
  candidate : Expr → CheckM Bool
    | .binary op a b => do
      unless op == .and || op == .or do return (lacking (← formTy (.binary op a b))).isSome
      if nestedTest b then
        unless ← candidate a do return false
        candidate b
      else
        unless ← candidate b do return false
        candidate a
    | .withDrops e _ _ _ => candidate e
    | e => do pure (lacking (← formTy e)).isSome

namespace Before

/-- Whether the expression `e` is an open literal that holds a literal. -/
def holdsLiteral : Expr → Bool
  | .list .unknown es => es.any (· matches .list ..)
  | _ => false

/-- Whether the comparison `op` of `a` and `b`, of types `ta` and `tb`
found from their forms, has a literal that the compiler converts to the
other operand's type: one that holds a literal, with types not known to
be the same, or one with no type compared with a list. -/
def convertsLiteral (op : BinOp) (a b : Expr) (ta tb : Option Ty) : Bool :=
  compares op && ((holdsLiteral a || holdsLiteral b) && (ta.isNone || ta != tb) ||
    a matches .list .unknown _ && tb matches some (.list _) ||
    b matches .list .unknown _ && ta matches some (.list _))

/-- The error of `op` that the forms of `a` and `b` give (`operandTy`),
before #166's conversions: an integer
literal's comparison with an array or a list is left to its overloads,
an empty literal with no type compared with an array has no type that
fits it, and a literal that the compiler converts (`convertsLiteral`) is
left to the checks that follow. -/
def operandMisfit (prog : Program) (op : BinOp) (a b : Expr) : CheckM (Option CheckError) := do
  let formTy := if op == .and || op == .or then lackingTy prog (operandTy prog) else operandTy prog
  let ta ← if intLiteral a then pure none else formTy a
  let tb ← if compares op && b matches .list .unknown [] then pure (some .unknown)
    else formTy b
  let tb := if convertsLiteral op a b ta tb then none else tb
  pure (binaryMisfit prog op ta tb <|> boolLiteralMisfit op ta b)

/-- Whether the operand `e` of `op` is passed by reference, before #166's
conversions: not beside a literal that the compiler converts. -/
def byRef (prog : Program) (op : BinOp) (e other : Expr) : CheckM Bool := do
  if !compares op then return false
  let t ← operandTy prog e
  if convertsLiteral op e other t (← operandTy prog other) then return false
  pure (t.bind (seqCompare op)).isSome

/-- The parameter that the right operand `b` is checked against, before
#166's conversions: only a list's `other` of `==` and `!=`. -/
def rightParam (op : BinOp) (a b : Expr) (ta : Ty) : Option (Fit × Param) :=
  if intLiteral a && op != .and && op != .or && op != .pow then
    some (.overload (binaryMethod op), ⟨.read, "rhs", .int⟩)
  else if (op == .eq || op == .ne) && ta matches .list _ && b matches .list (.list _) _ then
    some (.call, ⟨.read, "other", ta⟩)
  else none

end Before

/-- The error of the operator `op` that the forms of its operands `a` and
`b` give (`operandTy`), before they are read (`binaryMisfit`). A literal
on the right of a comparison is converted to the type of the left
operand, and one on the left to the type of the right one, unless that
is a literal too (`operandFit`), as the compiler converts the argument
of the method: one that does not fit is a type mismatch, but a literal
on the left with no type of its own, which the compiler reports as a
list it cannot type, keeps the checks it had before. A literal that
already has a type of its own, such as `List[u]()`, is not converted:
it is an operand of that type, and the operands' types decide. A comparison
with a literal that holds a place whose value is not implicitly copyable
keeps them all (`keepsBefore`), and so does any other operator, which
#166 does not change (`Before.operandMisfit`). An integer literal's
comparison with an array or a list is left to its overloads. -/
def operandMisfit (prog : Program) (op : BinOp) (a b : Expr) : CheckM (Option CheckError) := do
  if !compares op || (← keepsBefore prog op a b) then
    return ← Before.operandMisfit prog op a b
  let ta ← if intLiteral a then pure none else operandTy prog a
  let tb ← operandTy prog b
  let fa ← if b matches .list .. || !(a matches .list .unknown _) then pure none
    else operandFit prog op a tb true
  let ta' := fitTy fa tb ta
  let fb ← operandFit prog op b ta'
  if fa == some (some false) && ta.isSome || fb == some (some false) then
    return some (.typeMismatch (ta'.getD .unknown) (tb.getD .unknown))
  pure (binaryMisfit prog op (if fa == some (some false) then none else ta') (fitTy fb ta' tb) <|>
    boolLiteralMisfit op ta b)

/-- Whether the operand `e` of the operator `op`, whose other operand is
`other`, is passed by reference, uncopied, as the comparisons of `Array`
and `List` take a `read` argument: a place, or a call that returns a
reference, compared as an array or a list (`seqCompare`). Beside a
literal `other` whose fit is not known, and which inference left
untyped, a list, or an array when `other` holds a literal, keeps the
checks it had before #166, a copy. `left` holds when `other` is on the
left. -/
def byRef (prog : Program) (op : BinOp) (e other : Expr) (left := false) : CheckM Bool := do
  if !compares op then return false
  if ← (if left then keepsBefore prog op other e else keepsBefore prog op e other) then
    return ← Before.byRef prog op e other
  let t ← operandTy prog e
  if (← operandFit prog op other t left) == some none && literalTy other != t &&
      (holdsLiteral other || t matches some (.list _)) then
    return false
  pure (t.bind (seqCompare op)).isSome

/-- The parameter, with the fit of its call, that the right operand `b`
of the operator `op` is checked against as an argument, when it is one,
given the left operand `a` of type `ta`: an integer literal's operators
take an `Int` `rhs` and have several overloads (`noMatchingMethod`), and
the comparisons of an array or a list take an `other` of its type, to
which a literal on the right is converted (`convertsTo`). Inference gives
such a literal that type. -/
def rightParam (op : BinOp) (a b : Expr) (ta : Ty) : Option (Fit × Param) :=
  if intLiteral a && op != .and && op != .or && op != .pow then
    some (.overload (binaryMethod op), ⟨.read, "rhs", .int⟩)
  else if convertsTo op ta && literalTy b == some ta then
    some (.call, ⟨.read, "other", ta⟩)
  else none

/-- The parameter that the right operand `b` of the operator `op` is
checked against, given the type of `a`: `rightParam`, or the one it had
before #166 when the comparison keeps those checks (`keepsBefore`). That
is decided before `a` is read. -/
def rightParamOf (prog : Program) (op : BinOp) (a b : Expr) :
    CheckM (Ty → Option (Fit × Param)) := do
  pure ((if ← keepsBefore prog op a b then Before.rightParam else rightParam) op a b)

/-- The type of the result of the operator `op` on operands of types `ta`
and `tb`: a method that a type lacks first, or the misfit of a comparison
of arrays or lists, then a `Bool` for such a comparison, and `binaryTy`
for any other, which gives the operand of `and` and `or` that decides
when both have the same struct type, which has `__bool__` (#191), or are
both `Int`s or both lists (#187). -/
def methodBinaryTy (prog : Program) (op : BinOp) (ta tb : Ty) : Except CheckError Ty :=
  match binaryMisfit prog op (some ta) (some tb) with
  | some err => throw err
  | none => if (seqCompare op ta).isSome then pure .bool else binaryTy op ta tb

/-- Rejects a slice of a value of type `t` that has no method for it
(#1225), once `typing` has typed its parts: an array has other getters, so
`noMatchingMethod`, and any other value takes no slice, `notAList`. -/
def rejectSliceReceiver (t : Ty) (m : Name) (typing : CheckM Unit) : CheckM Unit :=
  if (sliceOf m).isSome then
    rejectAfter typing
      (if t matches .array .. then .noMatchingMethod (getterName m) else .notAList t)
  else pure ()

/-- The signature of the method `m` called with `n` arguments on a value
of type `t` (`methodSig`). When `t` has no such method but a field `m`,
the call is one of the field: its type has no `__call__`, which is
`missingMethod` once `typing` has typed the call's arguments, since the
compiler finds the field and types them before it looks up `__call__`
(#196). A field whose struct type declares `__call__` never reaches it:
inference makes the call one of the method. A call that no method of
its name fits is `noMatchingMethod`, and one that two fit equally well
`ambiguousCall` (#761), once `typing` has typed its arguments, whose own
errors come first (#417). -/
def calledMethodSig (prog : Program) (t : Ty) (m : Name) (n : Nat) (typing : CheckM Unit) :
    CheckM Signature :=
  match methodSig prog t m n with
  | .ok sig => pure sig
  | .error err@(.noMatchingMethod _) | .error err@(.ambiguousCall _) => rejectAfter typing err
  | .error err => do
    rejectMisfit (lacks prog "__call__" (fieldOf prog t m).toOption) typing
    rejectSliceReceiver t m typing
    throw err


end MojoGrimoire.Check
