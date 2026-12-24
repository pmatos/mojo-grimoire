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
`exp` is: a type of optional values wraps it (`wrapped`). -/
def inferWrapped (prog : Program) (exp : Ty) (infer : Ty → Expr × Option Ty) : Expr × Option Ty :=
  match heldTy? prog exp with
  | some u => (wrapped exp u (infer .unknown)).getD (infer exp)
  | none => infer exp

/-- The construction `Optional[T](e₁, …, eₙ)` of the type `t`, whose values
hold a `u`: `infer` gives the arguments where the type it takes is expected
of them. -/
def optionalCreation (t u : Ty) (n : Nat) (infer : Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  let empty := (holding t u [], some t)
  if n == 0 then empty else
  match infer .unknown with
  | [(e, some s)] =>
    if s == .noneType && u != .noneType then empty
    else if s == t then (e, some t)
    else (holding t u ((infer u).map Prod.fst), some t)
  | [_] => (holding t u ((infer u).map Prod.fst), some t)
  | es => (.call (typeName t) (es.map Prod.fst), some t)

/-- The parameters of the initializer of `t`, when it is a type of
dictionaries, of their pairs or of sets that the program declares. -/
def libraryInit (prog : Program) (t : Ty) : Option (List Param) :=
  match t with
  | .struct s => if isLibraryName s then (callSig prog s).toOption.map (·.params) else none
  | _ => none

/-- The variable declared with the bare type `Optional` from the inferred
`r`: it holds a value of the type that `r` has, unless that is optional. -/
def bareOptional (r : Expr × Option Ty) : Expr × Option Ty :=
  match materialized r.1 r.2 with
  | some t => if isOptionalTy t then r else
    let u := Ty.struct (optionalName (Print.tyText t))
    (holding u t [r.1], some u)
  | none => r

/-- The call `Optional(x)` of the prelude's name: it holds a value of the
type that `x` has on its own. `args` holds the inferred arguments. -/
def optionalConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) :=
  if f != "Optional" || !builtinName prog f then none else
  match args.get with
  | [r] => if (materialized r.1 r.2).isSome then some (bareOptional r) else none
  | _ => none

/-- The call `Atomic(x)` in a program that imports the type: it holds a value
of the type that `x` has on its own (#1906). -/
def atomicConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == "Atomic" && prog.imported.contains f)
  let [(e, t)] := args.get | none
  let s := appliedName f [Print.tyText (← materialized e t)]
  pure (.call s [e], some (.struct s))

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
have it, which tells whether they own the same value. A struct has it by its
method `__is__`, or `__isnot__`. -/
def identity (prog : Program) (full : Bool) (a b : Expr × Option Ty) : Expr × Option Ty :=
  if let some r := noneTest prog full false a b then r
  else if let some (s, _) := declaredMethod prog a.2 sameValue then
    let same := .call (methodCallee s sameValue) [borrowedTransfer a.1, borrowedTransfer b.1]
    (if full then .unary .not same else same, some .bool)
  else if (a.2.bind (heldTy? prog)).isSome then (.call isCall [b.1], some .bool)
  else if let some (s, fd) := declaredMethod prog a.2 (if full then "__isnot__" else "__is__") then
    (.call (methodCallee s fd.name) [borrowedTransfer a.1, borrowedTransfer b.1], some fd.result)
  else (.call isNotCall [], some .bool)

/-- The operator that the callee `f` stands for on the operands that `args`
gives, if it is `is` or `is not` (`identity`), or a chain of comparisons,
which gives what the first of them does (`chainCall`), or a static method called
through a value, which gives what the method does (`throughValueCall`). -/
def identityCall (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) :=
  if f == chainCall then some (.call chainCall (args.get.map (·.1)), args.get.head?.bind (·.2)) else
  if f == throughValueCall then some (.call throughValueCall (args.get.map (·.1)), args.get.getLast?.bind (·.2)) else
  if f != isCall && f != isNotCall then none else
  match args.get with
  | [a, b] => some (identity prog (f == isNotCall) a b)
  | _ => none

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
  pure (.call (methodCallee (typeName t) m) [borrowedTransfer a.1, borrowedTransfer b.1], some .bool)

/-- The elements of a literal that no type is expected of, where the others
take the type of the first that is an optional value (`wrapped`). -/
def mergedOptionals (prog : Program) (es : List (Expr × Option Ty)) : List (Expr × Option Ty) :=
  match es.findSome? fun (_, t) => t.bind fun t => (heldTy? prog t).map (t, ·) with
  | some (t, u) => es.map fun r => (wrapped t u r).getD r
  | none => es

end MojoGrimoire.Parse
