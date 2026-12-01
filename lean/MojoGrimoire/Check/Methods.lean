import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.Operators

/-!
The methods that operators and calls need, and the two errors found from
the types of their operands alone (#88, #176).

Mojo's operators are methods of their operand's type: `a + b` calls
`a.__add__(b)`, `-a` calls `a.__neg__()`, and `not a`, `a and b` and
`a or b` call `__bool__` on each operand. A type that lacks the method
is the compiler's error "'T' does not implement the '__X__' method",
`missingMethod`: a `Bool` has no arithmetic and no negation, a list no
`-`, `//`, `%`, ordering or negation, an array no arithmetic, negation
or `__bool__`, a struct only the methods it declares, and `None` none.
The methods that a trait such as `Equatable` supplies are not yet
modelled (#194). A variable that is called is such a value too: its type
lacks `__call__`; so is a field called as a method, `p.m(…)`, when the
receiver's struct has no method `m` (#196). Inside its scope a variable, or a parameter, hides a
function, `len`, `range`, `print` or a struct of the same name in a call,
and a type of its name in a type (`valueAsType`, #193). An operator or a call whose
operand is a struct that declares the method is a call of the method,
which inference makes (`MojoGrimoire.Parse.Dispatch`, #191): it reaches
the checker as any other call, a method that a struct lacks only for
`p += e`. Such a call of `__iadd__` needs a receiver that may change
(`requireInPlace`).

An integer literal, and an expression made only of them and of
arithmetic (`intLiteral`), has the type `IntLiteral`, whose operators have
several overloads: a right operand that is no `Int` fits none, and the
compiler reports only that, `noMatchingMethod`. So does an index of a
list or an array that is no `Int`, and any misfit of a list's `pop`,
whose overloads also differ. An index of an `Int` has one overload, and
its misfit stays a type mismatch.

The compiler types every operand before it looks up the method, and
reads them only in a later pass. So the checker finds a missing method
from the operands' types (`operandTy`) before it reads them; the operands
are then typed, so that an error inside one comes first (`rejectAfter`).
It finds it again once the operands are read, from their checked types,
when their form did not give one. A misfit of the built-in `len` is found
the same way (`lenCall`), and a wrong number of its arguments once they
are typed (#190). A misfit of a method's overload set is found as
an ordinary call finds its misfit; the type phase finds it before the
flow phase reads the argument, so an uninitialized argument of the wrong
type is its misfit first, as the compiler reports it (#96 part 4).

The comparisons of arrays and lists, and the operands they read by
reference, are `MojoGrimoire.Check.Compare`'s.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The method that the binary operator `op` calls: on its left operand,
or `__bool__` on each operand of `and` and `or`. -/
def binaryMethod : BinOp → Name
  | .add => "__add__"
  | .sub => "__sub__"
  | .mul => "__mul__"
  | .floorDiv => "__floordiv__"
  | .mod => "__mod__"
  | .lt => "__lt__"
  | .le => "__le__"
  | .gt => "__gt__"
  | .ge => "__ge__"
  | .eq => "__eq__"
  | .ne => "__ne__"
  | .and | .or => "__bool__"

/-- The method that the reflected binary operator `op` calls on its right
operand. -/
def reflectedMethod : BinOp → Name
  | .add => "__radd__"
  | .sub => "__rsub__"
  | .mul => "__rmul__"
  | .floorDiv => "__rfloordiv__"
  | .mod => "__rmod__"
  | .lt => "__gt__"
  | .le => "__ge__"
  | .gt => "__lt__"
  | .ge => "__le__"
  | .eq => "__eq__"
  | .ne => "__ne__"
  | .and | .or => "__bool__"

/-- The method that the unary operator `op` calls on its operand. -/
def unaryMethod : UnOp → Name
  | .neg => "__neg__"
  | .not | .truth => "__bool__"

/-- Whether a value of type `t` has the method `m`, of those that the
model's operators and calls need. A struct has those it declares; the
defaults of its traits are not yet modelled (#194). A string literal is
only printed: the model claims nothing of its methods. -/
def hasMethod (prog : Program) (t : Ty) (m : Name) : Bool :=
  match t with
  | .int => m != "__call__"
  | .bool => ["__lt__", "__le__", "__gt__", "__ge__", "__eq__", "__ne__", "__bool__"].contains m
  | .list _ => ["__add__", "__mul__", "__eq__", "__ne__", "__bool__"].contains m
  | .array .. => ["__lt__", "__le__", "__gt__", "__ge__", "__eq__", "__ne__"].contains m
  | .struct s => (findStruct prog s).any fun sd => (findMethod sd m).isSome
  | .noneType | .unknown => false
  | .str => true

/-- Whether the method `m` of a value of type `t` has several overloads,
of the methods that the model calls: a list's `pop`, and `__getitem__`
of a list or an array, which an index calls. -/
def overloaded (t : Ty) (m : Name) : Bool :=
  t matches .list _ && m == "pop" || t matches .list _ | .array .. && m == "__getitem__"

/-- Whether the expression `e` is an integer literal, or is made only of
them, negation and arithmetic (`constInt`): its type is `IntLiteral`,
whose operators have several overloads. -/
def intLiteral : Expr → Bool
  | .int _ => true
  | .unary .neg a => intLiteral a
  | .binary op a b => op.arith.isSome && intLiteral a && intLiteral b
  | _ => false

/-- The truth value of `e` when it is a constant test, and whether an
integer literal gives it: a `Bool` literal, an integer literal
expression (`intLiteral`), or `not` or `truth` of one. The compiler
folds such a test, and code that it makes dead is no use of what it
names: a value used only there dies earlier than the model destroys it
(#346). The model keeps the `typeMismatch` it gave before #187 where an
`Int` or a list makes code dead (`deadRight`, `MojoGrimoire.Check.checkCond`). -/
def constTest : Expr → Option (Bool × Bool)
  | .bool b => some (b, false)
  | .unary .not a => (constTest a).map fun (v, i) => (!v, i)
  | .unary .truth a => constTest a
  | e => if intLiteral e then (constInt e).map fun k => (k != 0, true) else none

/-- Whether the right operand `b` of `and` or `or` (`isOr`) is dead code
that the left operand `a`, a constant test (`constTest`), makes, beside
an `Int` or a list: an integer literal on the left, or a `Bool` literal
beside an `Int` or a list that inference tests. A literal on the right
uses nothing. -/
def deadRight (isOr : Bool) (a b : Expr) : Bool :=
  match constTest a with
  | some (v, fromInt) => v == isOr && (fromInt || b matches .unary .truth _) && (constTest b).isNone
  | none => false

/-- The type of the operand `e`, found from its form and from the types
of the places it names, without checking or reading it; `none` when that
does not give it, or fails. A call of the built-in `len`, which nothing
hides, gives an `Int`. A literal with no type expected has one only when
every element's form gives the same type: one whose elements differ, or
whose element's type its form does not give, is left to checking, which
reports their mismatch first. -/
def operandTy (prog : Program) (e : Expr) : CheckM (Option Ty) :=
  tryCatch (formTy e) fun _ => pure none
where
  /-- The type of `e` found from its form. -/
  formTy : Expr → CheckM (Option Ty)
    | .int _ => pure (some .int)
    | .bool _ => pure (some .bool)
    | .str _ => pure (some .str)
    | .place p | .copy p | .transfer p => do pure (some (← placeTy prog p))
    | .call f _ => do
      if (← findVar f).isSome then pure none
      else pure (match callSig prog f with
        | .ok sig => some sig.result
        | .error _ => if f == "len" then some .int else none)
    | .method p m args => do
      pure ((methodSig prog (← placeTy prog p) m args.length).toOption.map (·.result))
    | .unary op _ => pure (some (if op == .neg then .int else .bool))
    | .binary op a b => do
      if op == .and || op == .or then
        let tb ← formTy b
        if !(tb.any testedSame) then return some .bool
        pure (if (← formTy a) == tb then tb else some .bool)
      else pure (some (binaryResult op))
    | .list .unknown (e :: es) => do
      let u ← formTy e
      pure (if ← sameTy u es then u.map (.array · (es.length + 1)) else none)
    | .list .int [_] => pure (some .int)
    | .list t@(.list _) _ | .list t@(.array ..) _ => pure (some t)
    | .listInit u _ => pure (some (.list u))
    | .withDrops e _ _ _ => formTy e
    | _ => pure none
  /-- Whether the form of each of `es` gives the type `u`. -/
  sameTy (u : Option Ty) : List Expr → CheckM Bool
    | [] => pure true
    | e :: es => do pure ((← formTy e) == u && (← sameTy u es))

/-- `missingMethod` of the type `t` and the method `m`, when `t` is known
and lacks `m`. -/
def lacks (prog : Program) (m : Name) : Option Ty → Option CheckError
  | some t => if hasMethod prog t m then none else some (.missingMethod t m)
  | none => none

/-- The error of the operator `op` that the type `ta` of its operand
gives, when it is known: the method that the type lacks. -/
def unaryMisfit (prog : Program) (op : UnOp) (ta : Option Ty) : Option CheckError :=
  lacks prog (unaryMethod op) ta

/-- The misfit of the built-in `len` whose one argument has the type `t`.
A list, an array and an `Int`, a SIMD vector of width 1, fit; a string is
left to the check of a string outside `print`, and an unknown type to
checking. Any other type is `noMatchingInit` of `t`: a `Bool`, `None` and a
struct, which the model does not tell apart by its `Sized` conformance
(#190, #230). -/
def lenMisfit : Ty → Option CheckError
  | .list _ | .array .. | .int | .str | .unknown => none
  | t => some (.noMatchingInit t)

/-- Rejects with `err`, found from the types of operands, once `typing`
has typed them in the type phase (`inTypePhase`): an error inside an operand, which the
compiler finds as it types it, comes first. -/
def rejectAfter {α : Type} (typing : CheckM Unit) (err : CheckError) : CheckM α := do
  inTypePhase typing
  throw err

/-- Runs `check`, and when it fails with an error of the type phase, runs
`typing` first, in the type phase, so that an error it finds comes first
(`rejectAfter`). An error of a later phase comes only once the type
phase has passed what `typing` types. -/
def typedFirst {α : Type} (typing : CheckM Unit) (check : CheckM α) : CheckM α :=
  tryCatch check fun err => if err.phase == .type then rejectAfter typing err else throw err

/-- Whether the place `p` goes through a subscript of a struct that
declares `__getitem__` or `__setitem__`, which the model types only
through the call that inference makes of it (#198): such a place has no
type here, and is left to the checks that report its error, as
`rejectSetterOnly` leaves it. -/
def throughGetter (prog : Program) : Place → CheckM Bool
  | .var _ => pure false
  | .field p _ | .transferred p => throughGetter prog p
  | .index p _ => do
    let t ← tryCatch (placeTy prog p) fun _ => pure .unknown
    if hasMethod prog t "__getitem__" || hasMethod prog t "__setitem__" then pure true
    else throughGetter prog p

/-- Checks the arguments of a call by `check`, in the compiler's order
(#89, #96 part 9). When `check` fails with an error of the type phase,
the arguments' own expressions are typed first, by `typing`, and an
error inside one comes first (`rejectAfter`); an error of a later phase
comes only once the type phase has passed them. Then comes `arity`, the misfit of the number of
arguments, then each argument's type and mutability, left to right, the
receiver first, and only then the implicit copies: when `check` fails
with an implicit copy, it runs again from the same state without them
(`copyChecks`), and a misfit that it finds comes first. Last, the
locations `locs` that the arguments pass, found before they were
checked, must not alias a mutable one (`checkExclusive`). -/
def callOrder {α : Type} (typing : CheckM Unit) (arity : Option CheckError)
    (locs : List PassedLoc) (check : CheckM α) : CheckM α := do
  let r ← typedFirst typing do
    if let some err := arity then throw err
    copyLast check
  checkExclusive locs
  pure r

/-- The misfit of a call of `callee` of fit `fit` with `m` arguments to
`n` parameters, when they differ. -/
def arityMisfit (fit : Fit) (callee : Name) (n m : Nat) : Option CheckError :=
  if n == m then none else some (fit.misfit (CheckError.arityMismatch callee n m))

/-- The error of the method `m` of a value of type `t` when it is an
operator method of a struct that takes another number of operands than its
operator (`operatorMisfit`), which the compiler reports as it resolves the
method's signature (#231). -/
def structMisfit (prog : Program) (t : Ty) (m : Name) : Option CheckError :=
  match t with
  | .struct s => ((findStruct prog s).bind (findMethod · m)).bind operatorMisfit
  | _ => none

/-- Checks the call of the method `m`, of signature `sig`, on the place `p`
of type `t`, whose indices are checked, with the arguments `args`, which
`check` checks against `sig`'s parameters as a call of the fit it is
given does: a method with several overloads reports every misfit as
`noMatchingMethod`, of its receiver too, such as a list that may not
change for `pop`. The arguments' own expressions, which `typing` types,
come before any misfit, and the receiver is passed before the arguments
are matched, in the order of `callOrder` (#89), which checks the
exclusivity of the receiver too. Before all of it, the compiler resolves
the method's signature: an operator method of a struct that takes another
number of operands than its operator is that error (`operatorMisfit`,
#231). The receiver is passed by its convention, but when
it is `q^` and `self` is `var`: then `q` is consumed once the arguments
are read. -/
def methodCall (prog : Program) (asRef : Bool) (p : Place) (t : Ty) (m : Name) (args : List Expr)
    (sig : Signature) (typing : CheckM Unit) (check : Fit → CheckM (List (List Place × Nat))) :
    CheckM Ty := do
  if let some err := structMisfit prog t m then throw err
  let some self := sig.self | throw (CheckError.invalidSelf m)
  let fit := if overloaded t m then Fit.overload m else .call
  let consumed := consumedReceiver self.conv p
  let recv ← match consumed with
    | some q => do pure [← passedPlace .mutable q]
    | none => if self.conv == .owned then pure [] else do pure [← passedPlace self.conv p]
  let locs := recv ++ (← locationArgs prog sig.params args)
  let (k, ks) ← callOrder typing (arityMisfit fit m sig.params.length args.length) locs do
    if consumed.isNone then passPlace prog fit m self.conv t p
    let k ← mark
    pure (k, ← check fit)
  recheckLocs prog (([p], k) :: ks)
  recheckLiterals prog args (ks.map (·.2))
  if let some q := consumed then let _ ← transferPlace prog q
  for q in ← changedArgs prog sig.allParams (.place p :: args) do changePlace prog q
  refResult prog asRef sig args

/-- The type of the result of the operator `op` on the operand `a` of type
`ta`: a method that the type lacks first, then `unaryTy`. `not` on the
test of a struct by its `__bool__` that inference made (`boolTest`)
takes only a `Bool`: the compiler inverts any other result with its
`__invert__`, which the model does not give yet, so `not` of an `Int`
that `__bool__` gives is `typeMismatch`, as before #187 (#420). -/
def methodUnaryTy (prog : Program) (op : UnOp) (a : Expr) (ta : Ty) : Except CheckError Ty :=
  match unaryMisfit prog op (some ta) with
  | some err => throw err
  | none =>
    if (boolTest a).isSome && ta != .bool then throw (.typeMismatch .bool ta) else unaryTy op ta

/-- Rejects with the error `misfit`, when there is one, as `rejectAfter`
does. -/
def rejectMisfit (misfit : Option CheckError) (typing : CheckM Unit) : CheckM Unit :=
  match misfit with
  | some err => rejectAfter typing err
  | none => pure ()

/-- Checks a call of the built-in `len` with the arguments `args`, which
`typing` types, and gives its `Int`. With one argument, a misfit found from
its form comes first, once they are typed (`rejectMisfit`); `reading` then
checks and reads it, and its checked type must fit (`lenMisfit`). Any other
number of arguments is `noMatchingInit` of `unknown`, once they are typed
(#190). -/
def lenCall (prog : Program) (args : List Expr) (typing : CheckM Unit)
    (reading : CheckM Ty) : CheckM Ty := do
  let [e] := args | rejectAfter typing (.noMatchingInit .unknown)
  rejectMisfit ((← operandTy prog e).bind lenMisfit) typing
  if let some err := lenMisfit (← reading) then throw err
  pure .int

/-- Rejects the call of the in-place method `f` of a struct, `p += e`
(`MojoGrimoire.Core.inPlaceCallee`), whose receiver `p` may not change,
once its indices are checked, before the method is looked up or its
arguments checked: the compiler requires a destination that may change
then, whatever the convention of the method's `self` (#191). -/
def requireInPlace (f : Name) (args : List Expr) : CheckM Unit := do
  if let (true, .place p :: _) := (inPlaceCallee f, args) then requireMutable p

/-- Rejects `p.copy()` when `p` has the type `None`, once `typing` has
typed `p` in the type phase (`inTypePhase`): `None` has no `.copy()`, and the compiler
says that it has no attributes as it types the call, before it reads `p`
(#131). An error found while typing `p` is left to the checks that follow,
and the state is restored. -/
def rejectNoneCopy (prog : Program) (p : Place) (typing : CheckM Unit) : CheckM Unit := do
  let s ← get
  let t ← try inTypePhase (do typing; placeTy prog p) catch _ => pure .unknown
  set s
  if t == .noneType then throw (CheckError.unknownAttribute (typeName t) "copy")

/-- Rejects a call of `f` when a variable in scope of that name hides the
function, `len`, `range`, `print` or the struct `f`, and its type has no
`__call__`, once `typing` has typed the call's arguments: the compiler
types them first (#176). A variable whose struct type declares `__call__`
never reaches it: inference makes the call one of the method (#191). -/
def rejectCalledVar (prog : Program) (f : Name) (typing : CheckM Unit) : CheckM Unit := do
  rejectMisfit (lacks prog "__call__" ((← findVar f).map (·.ty))) typing

/-- The signature of the method `m` called with `n` arguments on a value
of type `t` (`methodSig`). When `t` has no such method but a field `m`,
the call is one of the field: its type has no `__call__`, which is
`missingMethod` once `typing` has typed the call's arguments, since the
compiler finds the field and types them before it looks up `__call__`
(#196). A field whose struct type declares `__call__` never reaches it:
inference makes the call one of the method. -/
def calledMethodSig (prog : Program) (t : Ty) (m : Name) (n : Nat) (typing : CheckM Unit) :
    CheckM Signature :=
  match methodSig prog t m n with
  | .ok sig => pure sig
  | .error err => do
    rejectMisfit (lacks prog "__call__" (fieldOf prog t m).toOption) typing
    throw err

end MojoGrimoire.Check
