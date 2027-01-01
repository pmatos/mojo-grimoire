import MojoGrimoire.Parse.UnsettledArguments
import MojoGrimoire.Parse.TupleValues
import MojoGrimoire.Parse.OptionalTypes

/-!
How a value becomes an optional one (#1332).

Where an `Optional[T]` is expected, `None` is the empty one, and a value
whose own type is `T` is wrapped: it is taken as a `var` parameter takes its
argument. The value makes no other conversion on the way, so `3`, an `Int`,
does not become an `Optional[Float64]`. `Optional[T](x)` converts `x` to `T`
as an argument is, and `Optional(x)` finds `T` from `x`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The expression that `infer` gives for each type expected, where the type
`exp` is: a type of optional values wraps it (`wrapped`). A literal in `braces`
calls the initializer of the type instead, with what is in them (#1770). -/
def inferWrapped (prog : Program) (exp : Ty) (infer : Ty → Expr × Option Ty) (braces := false) :
    Expr × Option Ty :=
  match if braces then none else heldTy? prog exp with
  | some u =>
    let r := infer .unknown
    -- An argument by name keeps the name around the value that it becomes.
    if (splitKeyword r.1).1.isSome then infer exp else (wrapped exp u r).getD (infer exp)
  | none => infer exp

/-- The construction `Optional[T](e₁, …, eₙ)` of the type `t`, whose values
hold a `u`: `infer` gives the arguments where the type it takes is expected
of them. One given by the name `value` is what the new value holds, so an optional value of
the type `t` is none. -/
def optionalCreation (t u : Ty) (n : Nat) (infer : Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  let empty := (holding t u [], some t)
  if n == 0 then empty else
  let given := infer .unknown
  let named := given.any fun r => (splitKeyword r.1).1 == some "value"
  let plain (rs : List (Expr × Option Ty)) := if named then rs.map fun r => ((splitKeyword r.1).2, r.2) else rs
  let infer := fun t => plain (infer t)
  match plain given with
  | [(e, some s)] =>
    if (s == .noneType && u != .noneType) || s == noneTy then (emptyFrom t u e s, some t)
    else if named && heldStruct (typeName s) == heldStruct (typeName t) then (.call (noMatchName (typeName t)) [e], none)
    else if s == t then (e, some t)
    else if heldStruct (typeName s) == typeName t then (.list t [e], some t)
    else (holding t u ((infer u).map Prod.fst), some t)
  | [_] => (holding t u ((infer u).map Prod.fst), some t)
  | es => (construction t (es.map Prod.fst), some t)

/-- The parameters of the initializer of `t`, when it is a type of
dictionaries, of their pairs or of sets that the program declares. -/
def libraryInit (prog : Program) (t : Ty) : Option (List Param) :=
  match t with
  | .struct s => if isLibraryName (heldStruct s) then (callSig prog (heldStruct s)).toOption.map (·.params) else none
  | _ => none

/-- The variable declared with the bare type `Optional` from the inferred
`r`: it holds a value of the type that `r` has, unless that is optional. -/
def bareOptional (r : Expr × Option Ty) : Expr × Option Ty :=
  match materialized r.1 r.2 with
  | some t => if isOptionalTy t then r else
    let u := optionalOf t
    (holding u t [r.1], some u)
  | none => r

/-- The call `Optional(x)` of the prelude's name: it holds a value of the
type that `x` has on its own, which the name of a type is not. `args` holds the
inferred arguments. -/
def optionalConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) :=
  if f != "Optional" || !builtinName prog f then none else
  match args.get with
  | [r] => if r.2.any isTypeValueTy then some (.call (noMatchName f) [r.1], none) else if (materialized r.1 r.2).isSome then some (bareOptional r) else none
  | _ => none

/-- The call `Atomic(x)` in a program that imports the type: it holds a value
of the type that `x` has on its own (#1906). -/
def atomicConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == "Atomic" && prog.imported.contains f)
  let [(e, t)] := args.get | none
  let s := appliedName f [Print.tyText (← materialized e t)]
  pure (.call s [e], some (.struct s))

/-- The operation `m` of the type `Atomic`, whose name `x` stands without its arguments in a
program that imports it: the type is that of the `Atomic`, or the one of the number, that the
first of `args`, a pointer, gives (#1906). -/
def atomicOperation (prog : Program) (x m : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Name × Name) := do
  let base := (orderedForm? m).getD m
  guard (x == "Atomic" && prog.imported.contains x && atomicOperations.contains base)
  let t ← args.get.findSome? fun (e, t) => if e matches .int _ then none else some t
  let s ← match ← t with
    | .struct s => if genericOf? s == some x then some s else none
    | t => (pointerTy? t).map fun (u, _) => appliedName x [Print.tyText u]
  pure (s, if base == m then pointedForm m else orderedForm (pointedForm base))

/-- The test whether the optional value `r` is empty, or full when `full`
holds: what `__bool__` gives, or its opposite. -/
def emptyTest (prog : Program) (full : Bool) (r : Expr × Option Ty) : Option (Expr × Option Ty) := do
  let t ← r.2
  let _ ← heldTy? prog t
  let test := .call (methodCallee (typeName t) "__bool__") [borrowedTransfer r.1]
  pure (if full then test else .unary .not test, some .bool)

/-- Whether the operand `r` is `None`. -/
def isNone (r : Expr × Option Ty) : Bool := r.2 == some .noneType

/-- The operand `r` of `==` or `!=`, beside one of the type `exp`: it becomes
an optional value when that is one (`wrapped`). -/
def besideOptional (prog : Program) (exp : Option Ty) (r : Expr × Option Ty) : Expr × Option Ty :=
  (do
    let t ← exp
    wrapped t (← heldTy? prog t) r).getD r

/-- `a is b` or `a is not b`, or `a == None` and its like, on the inferred
operands: a test whether an optional value is empty (`emptyTest`). -/
def noneTest (prog : Program) (full either : Bool) (a b : Expr × Option Ty) :
    Option (Expr × Option Ty) :=
  if isNone b then emptyTest prog full a
  else if either && isNone a then emptyTest prog full b
  else none

/-- The method of a shared owner that tells whether another one owns the same
value (#1822). No program can write its name. -/
def sameValue : Name := "$is"

/-- `a is b`, or `a is not b` when `full` holds, on the inferred operands.
An optional value has the operator, and only `None` fits it. Two shared owners
have it, which tells whether they own the same value. An operand whose type is one of optional
values that no declaration has yet stays, so that inference finds the type
(`programTuples`). -/
def identity (prog : Program) (full : Bool) (a b : Expr × Option Ty) : Expr × Option Ty :=
  if let some e := [a.1, b.1].find? namesSeveral then (e, none)
  else if let some r := noneTest prog full false a b then r
  else if let some (s, _) := declaredMethod prog a.2 sameValue then
    let same := .call (methodCallee s sameValue) [borrowedTransfer a.1, borrowedTransfer b.1]
    (if full then .unary .not same else same, some .bool)
  else if (a.2.bind (heldTy? prog)).isSome then (.call isCall [b.1], some .bool)
  else (.call isNotCall (if a.2.any isOptionalTy then [a.1] else []), some .bool)

/-- The operation `op`, `==` or `!=`, on the inferred operands `a` and `b`,
of which one is an optional value: a test for `None` (`noneTest`), or the
method that compares two of one type, when what they hold can be compared.
`none` when neither is one, or the other has a method of its own. -/
def optionalComparison (prog : Program) (op : BinOp) (a b : Expr × Option Ty) : Option (Expr × Option Ty) := do
  guard (op == .eq || op == .ne)
  if let some r := noneTest prog (op == .ne) true a b then return r
  let (a, b) := (besideOptional prog b.2 a, besideOptional prog a.2 b)
  let t ← [a, b].findSome? fun r => r.2.filter fun t => (heldTy? prog t).isSome
  if a.2 != some t && (declaredMethod prog a.2 (binaryMethod op)).isSome then none else
  let m := binaryMethod op
  let m := if a.2 == b.2 && (declaredMethod prog (some t) m).isSome then m else operatorNoMatch m
  if a.2 == b.2 && unprovenMethod prog t (binaryMethod op) then
    return (.call (unmetCallee true (binaryMethod op)) [borrowedTransfer a.1, borrowedTransfer b.1], some .bool)
  pure (.call (methodCallee (typeName t) m) [borrowedTransfer a.1, borrowedTransfer b.1], some .bool)

/-- `a or b` or `a and b` on the inferred operands, of which one is an optional value and the
other of the type that it holds on its own: that one becomes an optional value too, and
the result is one of the two (#1332). A left operand is tested as what it is, and before
it is held: `a or o` is an empty value or the held `a`, then `o`, and `a and o` is the held `a` when it
tests false, or `o`. -/
def eitherOptional (prog : Program) (op : BinOp) (a b : Expr × Option Ty) : Option (Expr × Option Ty) := do
  guard (op == .and || op == .or)
  let holds (o r : Expr × Option Ty) : Option (Ty × Ty) := do
    let t ← o.2
    let u ← heldTy? prog t
    guard (materialized r.1 r.2 == some u)
    pure (t, u)
  if let some (t, u) := holds a b then
    let (e, _) ← wrapped t u b
    return (.binary op a.1 e, some t)
  let (t, u) ← holds b a
  guard (u == .bool || builtinTested u || (declaredMethod prog (some u) "__bool__").isSome)
  let f := functionName (if op == .or then "optionalKept" else "optionalPassed") ([u, t].map Print.tyText)
  return (.binary .or (.call f [a.1]) b.1, some t)

/-- The elements of a literal that no type is expected of, where the others
take the type of the first that is an optional value (`wrapped`). -/
def mergedOptionals (prog : Program) (es : List (Expr × Option Ty)) : List (Expr × Option Ty) :=
  match es.findSome? fun (_, t) => t.bind fun t => (heldTy? prog t).map (t, ·) with
  | some (t, u) => es.map fun r => (wrapped t u r).getD r
  | none => es

end MojoGrimoire.Parse
