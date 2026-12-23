import MojoGrimoire.Check.SliceMisfit
import MojoGrimoire.Check.ArgOrder
import MojoGrimoire.Check.Ownership
import MojoGrimoire.Check.Operation
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Signature
import MojoGrimoire.Check.GenericIndex

/-!
The methods that operators and calls need, and errors found from the types
of their operands alone.

Mojo's operators are methods of their type: `a + b` calls
`a.__add__(b)`, `-a` calls `a.__neg__()` and `~a` calls `a.__invert__()`.
`not a`, `a and b` and `a or b` call `__bool__` on each operand.
A type that lacks the method is the compiler's error "'T' does not implement the '__X__' method",
`missingMethod`: a `Bool` has no arithmetic and no negation, a list no
`-`, `//`, `%`, ordering or negation, an array no arithmetic, negation
or `__bool__`, a struct its declared and supplied methods, and `None` none.
A call of a variable or a field requires a function value or a type
with `__call__`. In `p.m(…)`, when the receiver's struct has no method
`m`, this rule applies to the field `m` (#196). Inside its scope a variable, or a parameter, hides a
function, `len`, `range`, `String`, `print` or a struct of the same name in a call,
and a type of its name in a type (`valueAsType`, #193). An operator or a call whose
operand is a struct that declares the method is a call of the method,
which inference makes (`MojoGrimoire.Parse.Dispatch`, #191): it reaches
the checker as any other call, a method that a struct lacks only for
`p += e`. Such a call of `__iadd__` needs a receiver that may change
(`requireInPlace`).

Integer literal arithmetic, including inversion (`intLiteral`), has
the type `IntLiteral`. Its operators have several overloads. A right
operand that is no `Int` fits none, giving `noMatchingMethod`. So does an index of a
list or an array that is no `Int`, and any misfit of a list's `pop`,
whose overloads also differ. An index of an `Int` has one overload, and
its misfit stays a type mismatch.

Mojo types operands before method lookup, and reads them in a later
pass. A missing method can be detected from `operandTy` before the
reads, but an operand's own error still comes first (`rejectAfter`).
When the form gives no type, use the checked type after reading it.
The same order applies to `len`, including its arity (`lenCall`, #190).
Overload resolution also precedes flow checks. An uninitialized
argument of the wrong type reports its misfit first (#96 part 4).

The comparisons of arrays and lists, and the operands they read by
reference, are `MojoGrimoire.Check.Compare`'s.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type suggested by the operand and the places it names, without
reading them. A literal with no type expected needs the same known type
for every element. Otherwise leave it to checking, which reports a
mismatch inside the literal first. -/
def operandTy (prog : Program) (e : Expr) : CheckM (Option Ty) :=
  tryCatch (formTy false e) fun _ => pure none
where
  /-- Range bounds, iterator arguments and String positions also use
  the result of a call through a function value or the builtin print. -/
  formTy (inArgument : Bool) : Expr → CheckM (Option Ty)
    | .int _ => pure (some .int)
    | .num x => pure (some (.num x.ty))
    | .bool _ => pure (some .bool)
    | .str s => pure (some (.str s))
    | .place p | .copy p | .transfer p => do pure (some (← placeTy prog p))
    | .callValue (.fn _ t _) _ _ => pure (if inArgument then some t else none)
    | .call f args => do
      if (← findVar f).isSome then pure none
      else if inArgument && f == "print" && builtinPrint prog then pure (some .noneType)
      else if builtinRange prog f then pure (some (RangeType.ofArity args.length (← rangeElem args)).ty)
      else if builtinIteration prog f then
        let [a] := args | pure none
        pure ((← argumentTy a).bind (iterationResult f))
      else if stringLiteralCall f then
        let ts ← formTys inArgument args
        pure ((stringOp f).bind (·.literalResult ts) <|> declaredResult prog f)
      else pure (declaredResult prog f)
    | .method p m args => do
      pure ((methodSig prog (← placeTy prog p) m args.length).toOption.map (·.result))
    | .unary .invert a => do pure ((← formTy inArgument a).bind fun t => (invertTy prog t).toOption)
    | .unary .neg a | .unary .pos a => do
      pure (some (((← formTy inArgument a).filter (· matches .num _)).getD .int))
    | .unary (.cast t) _ => pure (some (.num t))
    | .unary _ _ => pure (some .bool)
    | .binary op a b => do
      if op == .and || op == .or then
        let tb ← formTy inArgument b
        if !((tb.map textual).any testedSame) then return some .bool
        pure (decidingTy (← formTy inArgument a) tb <|> some .bool)
      else if computes op then pure (some (binaryResult op (← formTy inArgument a)))
      else pure (some .bool)
    | .list .unknown (e :: es) => do
      let u := (← formTy inArgument e).map textual
      pure (if ← sameTy inArgument u es then u.map (.array · (es.length + 1)) else none)
    | .list .int [_] => pure (some .int)
    | .list t@(.list _) _ | .list t@(.array ..) _ => pure (some t)
    | .listInit u _ => pure (some (.list u))
    | .withDrops e _ _ _ => formTy inArgument e
    | _ => pure none
  /-- Keep the argument context through nested operations. -/
  argumentTy (e : Expr) : CheckM (Option Ty) := tryCatch (formTy true e) fun _ => pure none
  /-- The first bound determines the range's scalar type. -/
  rangeElem : List Expr → CheckM Ty
    | .list .unknown es :: _ | .list .int es :: _ => rangeElem es
    | e :: _ => do
      if let .call f _ := e then
        if builtinRange prog f then return .int
      let first ← argumentTy e
      pure (first.filter (fun t => t == .bool || t.isNum) |>.getD .int)
    | [] => pure .int
  /-- Whether the form of each of `es` gives the type `u`, a literal
  `String` (`textual`). -/
  sameTy (inArgument : Bool) (u : Option Ty) : List Expr → CheckM Bool
    | [] => pure true
    | e :: es => do pure ((← formTy inArgument e).map textual == u && (← sameTy inArgument u es))
  /-- The types the forms of `es` give: the operands of a literal's
  operation, whose result may be a literal (`StringOp.literalResult`). -/
  formTys (inArgument : Bool) : List Expr → CheckM (List (Option Ty))
    | [] => pure []
    | e :: es => do pure ((← formTy inArgument e) :: (← formTys inArgument es))

/-- `missingMethod` of the type `t` and the method `m`, when `t` is known
and lacks `m`, or `violatedConstraint` when what it holds rules `m` out
(`constrainedMethod`). -/
def lacks (prog : Program) (m : Name) : Option Ty → Option CheckError
  | some t => if hasMethod prog t m then none
    else if constrainedMethod t m then some (.violatedConstraint t m)
    else some (.missingMethod t m)
  | none => none


/-- Whether the comparison `op` of two arrays, or two lists, of type `t` is
modelled, and then whether `t`'s element type conforms to the trait that
`op` needs: `Comparable` to order, `Equatable` for `==` and `!=`. Numbers,
`Bool`, `String` and arrays of them conform, and lists of them for `==` and `!=`;
`None` and a function type do not. A list has no order: it lacks the methods (`hasMethod`),
and does not conform as an element. An element type that holds a struct
is not modelled yet (#166). -/
def seqCompare (op : BinOp) : Ty → Option Bool
  | t@(.array u _) | t@(.list u) => if modelled u then conforms t else none
  | _ => none
where
  /-- Whether the comparison of a sequence of elements of type `u` is
  modelled. -/
  modelled (u : Ty) : Bool := compares op && !(elemBase u matches .struct _)
  /-- Whether the element type `u` conforms, when that is modelled. -/
  conforms : Ty → Option Bool
    | .num _ | .bool | .string => some true
    | .array u _ => conforms u
    | .list u => if op == .eq || op == .ne then conforms u else some false
    | .noneType | .fn .. => some false
    | _ => none

/-- The error of the comparison `op` of operands of types `ta` and `tb`,
when one is an array or a list whose comparison is modelled
(`seqCompare`): a type mismatch when the other is of another type, as the
compiler cannot convert it, the left one such a sequence, a number or a
`Bool`, then `violatedConstraint` when their element type does not
conform. -/
def seqMisfit (op : BinOp) : Option Ty → Option Ty → Option CheckError
  | some ta, some tb =>
    match seqCompare op ta, seqCompare op tb with
    | some ok, _ =>
      if ta != tb then some (.typeMismatch ta tb)
      else if ok then none else some (.violatedConstraint ta (binaryMethod op))
    | none, some _ => if ta matches .num _ | .bool then some (.typeMismatch ta tb) else none
    | none, none => none
  | _, _ => none

/-- The error of the call of the comparison method `m` of a sequence of
type `t` with the arguments `args`, from their types and before they are
read (`seqMisfit`): a type mismatch when the argument has another type, and
`violatedConstraint` when the element type does not conform. A call with
another number of arguments has no misfit here; the call's arity check
reports it, after the arguments' own expressions are typed. -/
def seqCallMisfit (prog : Program) (t : Ty) (m : Name) (args : List Expr) :
    CheckM (Option CheckError) := do
  match BinOp.ofMethod m, args with
  | some op, [a] => pure (seqMisfit op (some t) (← operandTy prog a))
  | _, _ => sliceMisfit t (operandTy prog) m args

/-- The error of the operator `op` that the type `ta` of its operand
gives, when it is known: the method that the type lacks. -/
def unaryMisfit (prog : Program) (op : UnOp) (ta : Option Ty) : Option CheckError :=
  lacks prog (unaryMethod op) ta

/-- The misfit of the built-in `len` whose one argument has the type `t`.
A list, an array, a view, a range and a number, a SIMD vector of width 1, fit; a String
or a literal requires a choice of length unit. Leave an unknown type to
checking. Any other type is `noMatchingInit` of `t`: `Bool`, `None` and a
struct, which the model does not tell apart by `Sized` (#190, #230). -/
def lenMisfit : Ty → Option CheckError
  | .string | .str _ | .struct "StaticString[]" | .listIter (.struct "$text") _ => some .ambiguousStringLength
  | .list _ | .array .. | .num _ | .unknown => none
  | .listIter _ (.view _) => none
  | t => if (rangeType? t).isSome then none else some (.noMatchingInit t)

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
  | .var _ | .deref .. => pure false
  | .field p _ | .transferred p => throughGetter prog p
  | .index p _ => do
    let t ← tryCatch (placeTy prog p) fun _ => pure .unknown
    if hasMethod prog t "__getitem__" || hasMethod prog t "__setitem__" then pure true
    else throughGetter prog p

/-- Checks the call of the method `m`, of signature `sig`, on the place `p`
of type `t`, whose indices are checked, with the arguments `args`, which
`check` checks against `sig`'s parameters as a call of the fit it is
given does: a method with several overloads reports every misfit as
`noMatchingMethod`, of its receiver too, such as a list that may not
change for `pop`. The arguments' own expressions, which `typing` types,
come before any misfit, and the receiver is passed before the arguments
are matched, in the order of `callOrder` (#89), which checks the
exclusivity of the receiver too: a misfit of the receiver waits for the
arguments' own expressions, and its implicit copy for their misfits
(`deferMatch`). The compiler resolves the signature first, including
an operator's operand count and result requirement (`operatorMisfit`,
#231, #200, #1172). The receiver is passed by its convention, but when
it is `q^` and `self` is `var`: then `q` is consumed once the arguments
are read. A receiver `held` in a hidden variable, the whole value of a call,
is taken by a `var` or `deinit` `self` with no copy (#1599). A range
initializer needs only the type of a plain receiver.
The arguments pass the locations of `methodArgLocs`, and an argument
stored back is checked again once the call is done, as a function's is
(`recheckIntElemArgs`). A method that changes what a view shows counts as an
access that changes it, and changes its elements, not the view (#1225). -/
def methodCall (prog : Program) (asRef : Bool) (p : Place) (t : Ty) (m : Name) (args : List Expr)
    (sig : Signature) (typing : CheckM Unit) (check : Fit → CheckM (List (List Place × Nat)))
    (held : Bool := false) : CheckM Ty := do
  if let some err := structMisfit prog (← get).resolved t m then throw err
  rejectMisfit (← seqCallMisfit prog t m args) typing
  let some self := sig.self | throw (CheckError.invalidSelf m)
  let fit := callFit t m
  let consumed := consumedReceiver self.conv p
  let isRange := (rangeType? t).isSome
  let reads := receiverEvaluated p m || !isRange
  let changing := isView t && changesView m
  let changes ← if changing then do pure ((← locOf prog (.place p)).any (·.2)) else pure false
  let recv ← match consumed with
    | some q => do pure [← passedPlace prog .mutable q]
    | none => if !reads || passedByValue prog self then pure [] else
        if changing then do
          pure [{ ← passedPlace prog (if changes then .mutable else .read) p with
            misfit := receiverMisfit t m changes }]
        else do pure [← passedPlace prog self.conv p]
  let locs := recv ++ (← methodArgLocs prog t m sig.params args)
  callOrder typing (arityMisfit fit m sig.params.length args.length) locs (do
    if reads && consumed.isNone then
      let c := if held && (self.conv == .owned || self.conv == .deinit) then .read else self.conv
      deferMatch (misfitRest typing (check fit)) (passPlace prog fit m c t p)
    let k ← mark
    pure (k, ← check fit)) fun (k, ks) => do
    if elementMisfit prog t m || changing && !changes then throw (.violatedConstraint t m)
    if isRange then checkRaises (m == "__next__")
    else if t matches .list _ then checkRaises (listMethodName m == "index")
    else if changing then checkRaises (m == "swap_elements")
    else if let .struct s := t then
      checkRaises (((findStruct prog s).bind (findMethod · m)).any (·.raises))
    recheckLocs prog (if reads then ([p], k) :: ks else ks)
    recheckLiterals prog args (ks.map (·.2))
    if gettersHaveCleanup prog args then
      checkGetterLoads prog args (.arguments sig.params false)
      if reads && self.conv != .owned then discard (readPlace prog p)
    args.forM (checkArgLiteralDrops prog)
    if let some q := consumed then let _ ← transferPlace prog q
    if m == "$moveIterator" && (t matches .listIter ..) then markMoved prog p
    if consumed.isNone then copiedReceiver sig self args
    for q in takenArgs sig.params args do markMoved prog q
    leaveEdge
    recordCall prog false m (.place p :: args) (.arguments sig.allParams false)
      ((if changing then [.index p (.int 0)] else []) ++ (← changedArgs prog sig.allParams (.place p :: args)))
    recheckIntElemArgs prog sig.params args ks
    refResult prog asRef sig args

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
  deadValue prog e
  pure .int

/-- Rejects the call of the in-place method `f` of a struct, `p += e`
(`MojoGrimoire.Core.inPlaceCallee`), or of `p += e` on a String
(`stringInPlace`), whose receiver `p` may not change,
once its indices are checked, before the method is looked up or its
arguments checked: the compiler requires a destination that may change
then, whatever the convention of the method's `self` (#191). -/
def requireInPlace (f : Name) (args : List Expr) : CheckM Unit := do
  if let (true, .place p :: _) := (inPlaceCall f, args) then
    requireMutable p

/-- Whether a value of the type `t` has no attributes, not even
`.copy()`: `None`, and a function value (#418). -/
def noAttributes (t : Ty) : Bool := t == .noneType || t matches .fn ..

/-- Look up the type without visiting any index. Reject a missing member on a
struct name first. Among typed receivers `None` and function values lack
`.copy()` here (#131). In that case type the place before reporting
the missing attribute. Otherwise leave its indices to `checkIndices`
so a copy nested in an index is checked just once (#815). -/
def rejectNoneCopy (prog : Program) (p : Place) (typing : CheckM Unit) : CheckM Unit := do
  rejectLackedMember prog p "copy"
  let t ← tryCatch (placeTy prog p) fun _ => pure .unknown
  rejectMisfit (if noAttributes t then some (.unknownAttribute (typeName t) "copy") else none) typing

/-- Rejects a call of `f` when a variable in scope of that name hides the
function, `len`, `range`, `print` or the struct `f`, and its type has no
`__call__`, once `typing` has typed the call's arguments: the compiler
types them first (#176). A variable whose struct type declares `__call__`
never reaches it: inference makes the call one of the method (#191). -/
def rejectCalledVar (prog : Program) (f : Name) (typing : CheckM Unit) : CheckM Unit := do
  rejectMisfit (lacks prog "__call__" ((← findVar f).map (·.ty))) typing

/-- The error of a read subscript of a value of type `t` that declares
`__setitem__` but no `__getitem__`: `missingMethod` of its getter, which
Mojo reports once it has typed the receiver (#298), after the setter's
resolution, whose error comes first (`structMisfit`, #231). -/
def missingGetter (prog : Program) (resolved : List Name) (t : Option Ty) : Option CheckError :=
  match t with
  | some t =>
    if hasMethod prog t "__setitem__" then
      (lacks prog "__getitem__" (some t)).map fun err =>
        (structMisfit prog resolved t "__setitem__").getD err
    else none
  | none => none

/-- Rejects the error of a read subscript of a value of type `t`
(`missingGetter`), and nothing when it gives none. -/
def rejectMissingGetter (prog : Program) (t : Option Ty) : CheckM Unit := do
  match missingGetter prog (← get).resolved t with
  | some err => throw err
  | none => pure ()

/-- What follows the call of the method `m` on the place `p` of type `t`.
A struct's method instantiates its body. A named range constructor
requires the same numeric type as `range`. An assignment to a slice
(#1225) names a place that may not change. -/
def afterMethod (prog : Program) (t : Ty) (p : Place) (m : Name) : CheckM Unit :=
  if (storeOf m).isSome then throw (.immutablePlace p)
  else if let some r := (rangeType? t).filter fun r => m == "__init__" && !r.supported then
    instThrow (.violatedConstraint r.elem "range")
  else if let .struct s := t then instCall prog (methodCallee s m) else pure ()

end MojoGrimoire.Check
