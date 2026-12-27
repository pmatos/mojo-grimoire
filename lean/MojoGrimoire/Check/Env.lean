import MojoGrimoire.Core.Chain
import MojoGrimoire.Check.Builtins
import MojoGrimoire.Check.Members
import MojoGrimoire.Check.HeldBounds
import MojoGrimoire.Check.HeldCalls
import MojoGrimoire.Check.VectorCalls
import MojoGrimoire.Check.ViewMethods
import MojoGrimoire.Check.PointerMethods
import MojoGrimoire.Check.RangeMethods
import MojoGrimoire.Core.Optional
import MojoGrimoire.Check.LateGetters
import MojoGrimoire.Check.NamedValues
import MojoGrimoire.Check.SpanMembers
import MojoGrimoire.Check.IntInPlace
import MojoGrimoire.Check.Exponent
import MojoGrimoire.Check.NumberCalls
import MojoGrimoire.Check.InputCalls
import MojoGrimoire.Check.TableCalls

/-!
What the checker looks up in a program: the signature of each call and method call
(from those of `MojoGrimoire.Check.MethodSignature`), and how the values of
a type are copied and destroyed. Inference, the
checker and elaboration all read the signatures of calls here.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether Mojo uses a value of type `t` by value where it would otherwise
use its location. This holds for the types in `Ty.byValue` (including
thin functions) and for structs that declare `TrivialRegisterPassable`.
Mojo copies such a value
when it is passed to a `read` parameter, and does not move it with `^`
(#131, #217). -/
def byValueIn (prog : Program) (t : Ty) : Bool :=
  t.byValue || match t with
    | .struct s => (dataStruct prog s).any (·.registerPassable)
    | _ => false

/-- Whether `p^` leaves the value of type `t` in `p` usable: one used by
value, and a view (#1225). -/
def keptByTransfer (prog : Program) (t : Ty) : Bool := byValueIn prog t || isView t

/-- The name of the type `t`, as Mojo writes it without its parameters. -/
def typeName : Ty → Name
  | .num t => t.name
  | .bool => "Bool"
  | .str _ => "StringLiteral"
  | .string => "String"
  | .noneType => "NoneType"
  | .unknown => "unknown"
  | .struct s => (rangeType? (.struct s)).elim (heldStruct s) (·.baseName)
  | .list _ => "List"
  | .listIter (.struct "$text") (.view _) | .listIter (.struct "$text") (.held ..) => "StringSpan"
  | .listIter _ (.view _) => "Span"
  | .listIter _ (.pointer ..) => "Pointer"
  | .listIter _ (.held ..) => "Span"
  | .listIter _ k => if k == .consuming then "_ListIterOwned" else "_ListIter"
  | .array .. => "Array"
  | .fn .. => "def"

/-- The method `fd` called as a function, its receiver first, or, when
it is `reflected`, with its first two inputs swapped, keeping the result in place
(`MojoGrimoire.Core.methodCallee`). -/
def asCallee (fd : FunDecl) (reflected : Bool) : FunDecl :=
  match reflected, fd.params with
  | true, [a, b, c] =>
    let ps := if a.conv == .out then [a, c, b]
      else if b.conv == .out then [c, b, a]
      else [b, a, c]
    { fd with params := ps }
  | true, a :: b :: ps => { fd with params := b :: a :: ps }
  | _, _ => fd

/-- The function that a call of `f` runs: the function `f`, or the
method that the callee `f` names (`MojoGrimoire.Core.methodCallee`). -/
def findCallee (prog : Program) (f : Name) : Option FunDecl :=
  match findFun prog f, calleeMethod f with
  | some fd, _ => some fd
  | none, some (s, m, reflected) =>
    ((findStruct prog s).bind (findMethod · m)).map fun fd =>
      turnedDecl (calleeTurns f).1 (asCallee fd reflected)
  | none, none => none

/-- The signature of a call of `f`: the construction of the struct `f`,
which takes the parameters of its `__init__` after `self`, or each field
`var` when the fieldwise initializer is selected. Both give the declared
struct type, also by an internal overload name. A trait or an archetype
has no initializer: its construction is `noMatchingInit` (#1333). Other calls
select the function `f` or the method it names, receiver first. A struct
wins over a function of the same name. An instance of a generic function
that the program lacks is its `instanceError`, and any other undeclared
function `unknownVariable` (#126). The built-in `len`, `print`,
`range`, `iter`, `next` and `String` have no declared signature either, and
`checkExprAs` handles them separately. The in-place operators of numbers
have their own signature (`numInPlaceSig`, `exponentSig`), and so has the value of an
element that is `None` (`noneCall`). An operand of `is` that
is not `None` fits no parameter of the operator (`isCall`), and a type with
no such operator lacks its method. A chain whose comparisons give no common
type is a mismatch of types (`chainMisfit`). A tuple literal that still has no type,
since an element has none, is `noMatchingInit`.
A method that the callee
names and its struct does not declare is `missingMethod` for `p += e`'s
in-place method (#191), as is `p *= e` on a String or a literal
(`missingInPlace`, #238), and otherwise `memberCallError` (#387, #1037). A call of an
overloaded name that no declaration fits is `noMatchingInit` for a
function or a static call, `noMatchingMethod` for an operator. A call
that two fit equally well is `ambiguousCall` of the function's or the
method's name (#417, #761). Numbers of a kind that a function of `std.math`
does not take are its `unmetError?`. -/
def callSig (prog : Program) (f : Name) : Except CheckError Signature :=
  if let some sig := stringSig f then pure sig else
  if let some sig := numInPlaceSig f <|> exponentSig f then pure sig else
  if let some sig := hashSig f <|> tableSig f <|> numberSig f <|> inputSig f <|> systemSig f then pure sig else
  if f == setCall then throw (.noMatchingInit .unknown) else
  if f == inCall || f == notInCall then throw (.missingMethod .unknown "__contains__") else
  if f == tupleCall || f == dictCall then throw (.noMatchingInit .unknown) else
  if f == fromAddress then pure fromAddressSig else
  if f == noneCall || f == fallsCall || (lackedTrait? f).isSome then pure ⟨none, [], .noneType, none, false⟩ else
  if let some sig := vectorSig f then pure sig else
  if f == isCall then pure ⟨none, [⟨.read, "other", .noneType⟩], .bool, none, false⟩ else
  if f == isNotCall then throw (.missingMethod .noneType "__is__") else
  if f == chainMisfit then throw (.typeMismatch .bool .unknown) else
  if let some why := misbinding? f then throw why.error else
  if let some fault := caseFault? f then throw fault.error else
  if let some t := missingInPlace f then throw (.missingMethod t "__imul__") else
  if let some (unproven, m) := unmetMethod? f then
    throw (if unproven then .unprovenConstraint m else .violatedConstraint .unknown m) else
  match calleeStruct prog f, findCallee prog f with
  | some sd, _ => match sd.init with
    | some fd =>
      let own := fd.params.head?.elim (.struct sd.name) (·.ty)
      pure ⟨none, fd.params.tail, if holdsPointer own then own else .struct sd.name, none, false⟩
    | none =>
      if let some e := sd.fields.findSome? (openNameError? ·.2) then throw e
      else if let some e := sd.fields.findSome? (openMember? ·.2) then throw e
      else if sd.fields.any (isTypeValueTy ·.2) then throw (.noMatchingInit (.struct sd.name))
      else if sd.fieldwiseInit then
        pure ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, ownType prog sd.name, none, false⟩
      else if sd.trait || sd.archetype && !sd.conformances.contains "Movable" then throw (.noMatchingInit (.struct f))
      -- Only the initializers that move and copy a value are left.
      else if sd.copying == .none then throw (.arityMismatch f 1 0)
      else throw (.noMatchingInit (.struct f))
  | none, some fd => match calleeMethod f with
    | some (s, m, _) =>
      if (findStruct prog s).any (·.trait) then throw (.unknownAttribute s m) else namedSignature prog s m (funSig fd false)
    | none => pure (funSig fd false)
  | none, none => if let some m := failedOperator f then throw (operatorError prog f m) else
    if isNoMatchName f then
      if let some m := stringMethod (markedBaseName f) then throw (.noMatchingMethod m) else
      match calleeMethod (markedBaseName f) with
      | some (s, "__init__", _) => throw (.noMatchingInit (.struct s))
      | _ => throw (.noMatchingInit .unknown)
    else
    if isAmbiguousName f then
      let g := markedBaseName f
      throw (.ambiguousCall ((calleeMethod g).elim g (·.2.1))) else
    match calleeMethod f with
    | some (s, m, _) =>
      throw (if constrainedMethod (.struct s) m then constraintError prog (.struct s) m
        else if inPlaceCallee f then .missingMethod (.struct s) m
        else if f == missingIter s then missingIterError prog s
        else memberCallError prog s m)
    | none => if let some sig := unfitSig f then pure sig else throw ((unmetError? f <|> instanceError prog f <|> importedMisfit? prog f).getD
        (if isOriginName f then .missingMethod (.struct f) "__call__"
          else if preludeTraits.contains f then .noMatchingInit (.struct f) else .unknownVariable f))

/-- The result known from a callee's declaration, including the built-in
`len` or `String` when nothing hides it. The form of a range depends on its bounds
and is chosen separately. -/
def declaredResult (prog : Program) (f : Name) : Option Ty :=
  if (typeValue? f).isSome then some (.struct f) else
  match callSig prog f with
  | .ok sig => some sig.result
  | .error _ => if f == "len" then some .int else if f == "String" then some .string else none

/-- How the values of the type `t` can be copied. A number, `Bool`, a literal,
`String`, `None` and functions are implicitly copyable, as in Mojo; a list
or an array only explicitly, with `.copy()`, and only when its elements
can be copied. -/
def copyingOf (prog : Program) : Ty → Copying
  | .num _ | .bool | .str _ | .string | .noneType | .fn .. => .implicit
  | .listIter _ k => if k == .consuming then .none else .implicit
  | .struct s => (dataStruct prog s).elim (if Ty.struct s == errorTy prog then .implicit else .none) (·.copying)
  | .list t | .array t _ => if copyingOf prog t == .none then .none else .explicit
  | .unknown => .none

/-- The internal name of reflection on the fields of an Equatable struct.
It cannot be written in source. -/
def fieldEquality : Name := "$fieldEquality"

/-- Whether one of the traits `ks`, or one of the program that they inherit, is one
of `wanted`, looked for `n` levels deep. -/
def namesOneOf (prog : Program) (wanted : List Name) : Nat → List Name → Bool
  | 0, _ => false
  | n + 1, ks => ks.any fun k => wanted.contains k ||
      (findStruct prog k).any fun sd => sd.trait && namesOneOf prog wanted n sd.conformances

/-- Whether the type `t` implements Equatable. A method named `__eq__` alone
does not declare the trait. -/
def equatable (prog : Program) : Ty → Bool
  | .num _ | .bool | .string => true
  | .list u | .array u _ => equatable prog u
  | .struct s => (findStruct prog s).any fun sd =>
    namesOneOf prog ["Equatable", "Comparable", "KeyElement"] (prog.structs.length + 1) sd.conformances
  | .listIter _ (.pointer ..) => true
  | .listIter u (.held ..) => u == .struct "$text" || equatable prog u
  | t => isTextSpan t

/-- The signature of the method `m` on a value of type `t`, called with `n`
arguments: one of a list's or an array's methods, or a method of a
struct, whose first input takes the receiver. Copyable data types have `copy`
(`copySig`), a list and an array whatever their elements, and a struct
unless it declares a method or a field of that name; a struct that cannot
be copied has no `copy`, which the compiler reports as `uncopyable`
(#410). On a list whose elements cannot be copied, `resize` with a
fill value, `extend` from a span and a strided slice give `noMatchingMethod`. All require
`Copyable` (#910, #907, #1225). So does a comparison of a view whose
elements are not `Equatable`. The other methods that a type lacks, and `copy` on
`None` or a function, are unknown attributes, named with the type's name. A call of an
overloaded method that no declaration fits is `noMatchingMethod`, and one
that two fit equally well `ambiguousCall` (#417, #761). `$takeFirst` of
any other value gives the value, for the name of a loop that made it (#1825). -/
def methodSig (prog : Program) (t : Ty) (m : Name) (n : Nat) : Except CheckError Signature :=
  let noMethod : Except CheckError Signature :=
    if m == "copy" && t matches .list _ | .array .. | .num _ | .bool | .string then pure (copySig t)
    else if isNoMatchName m then throw (.noMatchingMethod (markedBaseName m))
    else if isForeignText t && (m == "__getitem__" || m == offsetPlace) then throw (.notAList t)
    else if isTextSpan t then throw (lackedSpanMethod m n)
    -- What it merges with is a parameter, which no argument gives (#1753).
    else if (isView t || isPointer t) && m == "__merge_with__" then throw (.arityMismatch m 0 (n + 1))
    else throw (.unknownAttribute (typeName t) m)
  if let some why := misbinding? m then throw why.error else
  if m == pointerMaker then pure (pointerMakerSig t (n > 0)) else
  if let some u := heldFrom? t m then pure (viewHeldSig u) else
  if let some sig := viewsSig? t m <|> (if t == .string then textPointer m else elementsPointer t m) then pure sig else
  if m == "$takeFirst" && !(t matches .list _ | .array .. | .listIter ..) then
    pure ⟨some ⟨.owned, "self", t⟩, [], t, none, false⟩ else
  match t with
  | .listIter u k => match if isPointer t then pointerMethod u k m n else viewMethod u k m <|> iteratorMethod u k m with
    | some sig =>
      if let some e := spreadError? u k m then throw e
      else if (changesTarget m && k matches .pointer .reading _) || (laneMoves.contains m && !(u matches .num _)) then
        throw (.noMatchingMethod m)
      else if isView t && searchesView m && !equatable prog u then throw (.noMatchingMethod (viewMethodName m))
      else pure sig
    | none => noMethod
  | .list u => match listMethod u m n with
    | some sig =>
      if (m == "resize" || (extendSpanLength m).isSome || (sliced m).any (·.strided)) && copyingOf prog u == .none then
        throw (.noMatchingMethod (listMethodName (getterName m)))
      else pure sig
    | none => if seqMethod t m then pure (seqMethodSig t) else noMethod
  | .array u k => match arrayMethod u k m with
    | some sig => pure sig
    | none => if seqMethod t m then pure (seqMethodSig t) else noMethod
  | .struct s => do
    if let some sig := (rangeType? t).bind (rangeMethod · m n) then return sig
    let some sd := dataStruct prog s | throw (missingMember prog s m)
    let some fd := findMethod sd m | do
      if m == fieldEquality && equatable prog t then return seqMethodSig t
      if isNoMatchName m then throw (.noMatchingMethod (markedBaseName m))
      if isAmbiguousName m then throw (.ambiguousCall (markedBaseName m))
      if constrainedMethod t m then throw (constraintError prog t m)
      if t == staticText && m != "copy" then throw (lackedSpanMethod m n)
      if (isLibraryName s && m == "get" || isVariantName s && m.startsWith "$set") && !isKeywordDictTy t then
        throw (if unprovenMethod prog t m || lacksEvidence prog t m n then .unprovenConstraint m else .noMatchingMethod m)
      if m != "copy" || (fieldTy sd m).isSome then throw (.unknownAttribute (typeName t) m)
      if copyingOf prog t == .none then throw (if unprovenMethod prog t m then .unprovenConstraint m else uncopyable t)
      pure (copySig t)
    if fd.params.isEmpty then throw (.invalidSelf m)
    pure (funSig fd true)
  | _ => noMethod

/-- The type of the field `f` of a value of type `t`. A list exposes its
integer length. Struct fields have their declared types. A view of a text, a
`StaticString` too, has methods alone (`boundSpanMember`). -/
def fieldOf (prog : Program) (t : Ty) (f : Name) : Except CheckError Ty :=
  match t with
  | .list _ => if f == "_len" then pure .int else throw (.unknownAttribute (typeName t) f)
  | .struct s => do
    if t == staticText && f != staticField then throw (boundSpanMember f)
    let some sd := dataStruct prog s | throw (missingMember prog s f)
    let some ft := fieldTy sd f | throw (.unknownAttribute (typeName t) f)
    pure (inHeld prog sd.name t ft)
  | .listIter (.struct "$text") _ => throw (boundSpanMember f)
  | t => throw (.unknownAttribute (typeName t) f)

/-- The names of the fields of a value of type `t`: none unless `t` is a
struct. -/
def fieldNames (prog : Program) : Ty → List Name
  | .struct s => (dataStruct prog s).elim [] (·.fields.map (·.1))
  | _ => []

mutual
/-- Whether a parameter or a field may be declared with the type `t`:
a number type, `Bool`, `String`, `NoneType`, a struct of the program, a trait (`isTraitName`,
which no value converts to, and which is no type argument and no field's
type, #1333), what a text for C points to (#1907), a list or an array of such
values but traits, or a function type of such types with unnamed parameters
before distinct named ones (#418), and a known `abi` (#1907). One with a `ref`
parameter may only be the type of what a list or an array holds (#934). -/
def validTy (prog : Program) (t : Ty) (held := false) : Bool :=
  match t with
  | .num _ | .bool | .string | .str _ | .noneType => true
  | .struct s =>
    Ty.struct s == errorTy prog || .struct s == foreignText || (dataStruct prog s).isSome || isTraitName prog s
  | .listIter (.struct "$text") _ | .listIter .noneType (.pointer ..) | .listIter (.struct "NoneType[]") (.pointer ..) => true
  | .list t | .listIter t _ | .array t _ => validTy prog t true && !isTraitTy prog t
  | .fn ps r effect =>
    -- The result of a function type may be a reference to a value of such a type.
    if (referenceResult? (.fn ps r effect)).isSome then validParams prog ps else
    !(effect matches .abi _) && (held || !takesReference (.fn ps r effect)) && !badOrderInParams false ps && (repeatedParam [] ps).isNone &&
      validParams prog ps && validTy prog r
  | .unknown => false

/-- Whether each parameter of a function type has a type that a parameter
may be declared with (`validTy`). -/
def validParams (prog : Program) : FnParams → Bool
  | .nil => true
  | .cons x _ t ps => (validTy prog t || x == some raisesName && t == neverType) && validParams prog ps
end

/-- Whether the function `fd` may have its result's type: as a parameter may (`validTy`), or a type of functions
with a `ref` parameter when `fd` stands for an unknown value of compile time, or is `held` by a type of the library (#934). -/
def validResult (prog : Program) (fd : FunDecl) (held := false) : Bool :=
  fd.result == .noneType || validTy prog fd.result (held || fd.name.startsWith "value__v")

/-- The type of what a value of type `t` holds through its lists and arrays:
the element type, through any number of them, or `t` itself. -/
def elemBase : Ty → Ty
  | .struct s => .struct (heldStruct s)
  | .list t | .array t _ => elemBase t
  | t => t

/-- Whether a variable may be declared with the type `t`, which is also
the type of a literal's elements: as a parameter may (`validTy`), or
`None`, the type of a call that returns nothing, or a list or an array of
such values (#131). A type that inference cannot find is `unknown`, which
none may have. `held` is as for `validTy`. -/
def declarableTy (prog : Program) (t : Ty) (held := false) : Bool :=
  elemBase t == .noneType || validTy prog t held

/-- Whether a place passed to the parameter `prm` is passed by value: to a
`var` or `deinit` parameter, or a value used by value (`byValueIn`) to a
`read` one, which Mojo copies. Any other place is passed by reference. -/
def passedByValue (prog : Program) (prm : Param) : Bool :=
  prm.conv == .owned || prm.conv == .deinit || (prm.conv == .read && byValueIn prog prm.ty)

/-- The place that a method call consumes when its receiver `p` is `q^`
and its `self` has the convention `c`: `q`, when `self` is `var` or
`deinit`. Any other receiver is passed as its convention says. -/
def consumedReceiver (c : Conv) : Place → Option Place
  | .transferred q => if c == .owned || c == .deinit then some q else none
  | _ => none

end MojoGrimoire.Check
