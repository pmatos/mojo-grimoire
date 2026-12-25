import MojoGrimoire.Core.Formal
import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Check.TypeArity
import MojoGrimoire.Core.RangeType
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.ReferenceResult

/-!
Name resolution in type annotations. Resolve struct names against the
program and check the names bound by each function type independently.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name of the archetype of the type parameter `t` of the generic
function `g`: both names, with an identifier's characters for the signs in that
of a method (`S.m`), of a copy for some arguments (`packCopy`), of one of
several types (`packSlot`) and of one of several functions with a name. -/
def archetypeName (g t : Name) : Name :=
  "_" ++ t.replace "*" "_star_" ++ "_" ++ (((g.replace "." "_").replace "," "_and_").replace "*" "_star_").replace "$gather " "_gather_" |>.replace "#" "_of"

/-- The struct named `s`. For a construction, an overload name selects one
of several initializers (`StructDecl.variant`, #1405). Retain the declared
struct name and expose only the selected initializer. A source identifier
cannot contain `$`. -/
def findStruct (prog : Program) (s : Name) : Option StructDecl :=
  let s := heldStruct s
  match prog.structs.find? (·.name == s) with
  | some sd => some sd
  | none => do
    let k ← overloadIndex s
    (← prog.structs.find? (·.name == baseName s)).variant k

/-- The struct that the callee `f` constructs, if it names one. A
construction whose arguments have turns (`calleeTurns`) sees the parameters
of the initializer, or the fields that a fieldwise one takes, in the order
of the arguments (#1740). -/
def calleeStruct (prog : Program) (f : Name) : Option StructDecl :=
  if !f.startsWith "#" then findStruct prog f else
    let (ts, g) := calleeTurns f
    (findStruct prog g).map fun sd => match sd.init with
      | some fd => { sd with init := some { fd with params := inText (turnsAfter 1 ts) fd.params } }
      | none => { sd with fields := inText ts sd.fields }

/-- A handler always receives the built-in error, even in a program
with its own declaration named `Error`. -/
def errorTy (prog : Program) : Ty :=
  .struct (if (findStruct prog "Error").isSome then "Error$builtin" else "Error")

/-- The error for a member `m` of the type of the struct `s`, which declares nothing: an
`Error` has none of that name (#1918), and any other type is not there. -/
def missingMember (prog : Program) (s m : Name) : CheckError :=
  if .struct s == errorTy prog then .unknownAttribute "Error" m else .unknownStruct s

/-- The data declaration of a struct value. The private types of
`range` have fields and copying conventions but are never declarations
of the program, so looking up a callee still uses `findStruct`. -/
def dataStruct (prog : Program) (s : Name) : Option StructDecl :=
  findStruct prog s <|> (rangeType? (.struct s)).map (·.decl)

/-- The prefixes for operator errors inside a subscript in a type.
Preserve the Boolean receiver, as for a failed Boolean subscript.
The core has no type for the value of a type name. -/
def indexMissing (receiver : Ty) : Name :=
  if receiver == .bool then "$indexBool:" else "$indexMethod:"

def indexNoMatch : Name := "$indexNoMatch:"

def indexCall : Name := "$indexCall:"

/-- Recover a signature or argument error of a method used within
a type. A variable, operator or getter name contains no colon. -/
def indexCallError (x : Name) : Option CheckError := do
  let rest ← x.dropPrefix? indexCall
  match rest.toString.splitOn ":" with
  | ["arity", m, expected, actual] => pure (.arityMismatch m (← expected.toNat?) (← actual.toNat?))
  | ["immutable", n] => pure (.immutablePlace (.var n))
  | ["trait", s, t] => pure (.traitConformance s t)
  | ["value", n] => pure (.valueAsType n)
  | ["duplicate", n] => pure (.duplicate n)
  | ["recursive", n] => pure (.recursiveStruct n)
  | ["self", n] => pure (.invalidSelf n)
  | ["return", n] => pure (.invalidReturn n)
  | ["convention", n] => pure (.invalidConvention n)
  | ["origin", n] => pure (.invalidOrigin n)
  | ["escape", n] => pure (.escapingReference n)
  | ["manager", n] => pure (.consumingManager n)
  | ["exclusive", n] => pure (.argumentExclusivity (.var n))
  | ["type", n] => pure (.typeAsValue n)
  | _ => none

/-- Carry a malformed type from a callee's signature to the point
of lookup, without splicing its parameter list into the caller's.
The private parameter name cannot occur in source, and its type is
itself invalid. The result holds the original error payload. -/
def indexInvalidType (t : Ty) : Ty :=
  .fn (.cons (some "$index") .read (hiddenTy "$invalid") .nil) t .plain

def isIndexInvalid (ps : FnParams) (effect : Effect) : Bool :=
  Ty.fn ps .unknown effect == indexInvalidType .unknown

/-- Carry an index error to the position of its enclosing type.
Keep an unknown name so ordinary name resolution reports it there. -/
def indexErrorType : CheckError → Ty
  | .unknownVariable x => .struct x
  | .valueAsType x => hiddenTy (indexCall ++ "value:" ++ x)
  | .notAList (.struct s) => hiddenTy ("$indexStruct:" ++ s)
  | .notAList .bool => hiddenTy "$indexBool"
  | .notAList .noneType => hiddenTy "$indexNone"
  | .missingMethod (.struct s) "__getitem__" => hiddenTy ("$setterOnly:" ++ s)
  | .missingMethod .int "__call__" => hiddenTy "$callInt"
  | .missingMethod t m => hiddenTy (indexMissing t ++ m)
  | .noMatchingMethod m => hiddenTy (indexNoMatch ++ m)
  | .ambiguousStringIndex => hiddenTy "$indexString"
  | .arityMismatch m n k => hiddenTy s!"{indexCall}arity:{m}:{n}:{k}"
  | .immutablePlace (.var x) => hiddenTy (indexCall ++ "immutable:" ++ x)
  | .traitConformance s t => hiddenTy s!"{indexCall}trait:{s}:{t}"
  | .duplicate x => hiddenTy (indexCall ++ "duplicate:" ++ x)
  | .recursiveStruct x => hiddenTy (indexCall ++ "recursive:" ++ x)
  | .invalidSelf m => hiddenTy (indexCall ++ "self:" ++ m)
  | .invalidReturn m => hiddenTy (indexCall ++ "return:" ++ m)
  | .invalidConvention m => hiddenTy (indexCall ++ "convention:" ++ m)
  | .invalidOrigin m => hiddenTy (indexCall ++ "origin:" ++ m)
  | .escapingReference m => hiddenTy (indexCall ++ "escape:" ++ m)
  | .consumingManager s => hiddenTy (indexCall ++ "manager:" ++ s)
  | .argumentExclusivity (.var x) => hiddenTy (indexCall ++ "exclusive:" ++ x)
  | .typeAsValue x => hiddenTy (indexCall ++ "type:" ++ x)
  | .invalidType t => indexInvalidType t
  | _ => hiddenTy "$indexType"

/-- The error of a name marked by `hiddenTy`. A variable used directly
as a type is a dynamic value. Applied to type arguments, it is the
receiver of a subscript (#232). The internal names of those applications
start with a second `$`, which no source identifier can contain. A type
value has no type in the core calculus, so its actual type is `unknown`. -/
def hiddenTypeError (x : Name) : CheckError :=
  match x with
  | "$indexType" => .typeMismatch .int .unknown
  | "$indexPair" => .arityMismatch "__getitem__" 1 2
  | "$indexList" => .noMatchingMethod "__getitem__"
  | "$indexString" => .ambiguousStringIndex
  | "$indexArray" => .noMatchingMethod "__getitem_param__"
  | "$indexBool" => .notAList .bool
  | "$indexNone" => .notAList .noneType
  | "$callInt" => .missingMethod .int "__call__"
  | _ =>
    if let some m := x.dropPrefix? (indexMissing .bool) then .missingMethod .bool m.toString
    else if let some m := x.dropPrefix? (indexMissing .unknown) then .missingMethod .unknown m.toString
    else if let some m := x.dropPrefix? indexNoMatch then .noMatchingMethod m.toString
    else if let some err := indexCallError x then err
    else if let some s := x.dropPrefix? "$indexStruct:" then .notAList (.struct s.toString)
    else if let some s := x.dropPrefix? "$setterOnly:" then .missingMethod (.struct s.toString) "__getitem__"
    else .valueAsType x

/-- What a name written where a type is expected denotes (#1596): a type
values may have, a trait, a generic type whose parameters are not bound,
a compile-time value that is not a function, a function declared once,
an overloaded function, a value known only when the program runs, or
nothing in scope. -/
inductive NameKind where
  | type | trait | generic | value | function | overloaded | dynamic | unknown
  deriving BEq, Repr

/-- What the name `s` denotes where a type is expected (`NameKind`): a
declaration of the program before one of the prelude's. A struct of the
program, the built-in error and the private types of `range` are types,
and a trait of the program a trait; a function of the program declared
twice is overloaded, its second declaration under its internal name
(`overloadName`). A name of the prelude has its kind as the prelude's
tables give it, and any other name is unknown. A variable that hides
the name is found before this (`hiddenTy`). -/
def nameKind (prog : Program) (s : Name) : NameKind :=
  if Ty.struct s == errorTy prog || .struct s == foreignText then .type else
  match findStruct prog s with
  | some sd => if sd.trait then .trait else .type
  | none =>
    if (dataStruct prog s).isSome then .type
    else if prog.funs.any (·.name == overloadName s 1) then .overloaded
    else if prog.funs.any (·.name == s) then .function
    else if preludeTraits.contains s then .trait
    else if preludeGenerics.contains s || collectionGenerics.contains s then .generic
    else if preludeValues.contains s then .value
    else if preludeOverloaded.contains s then .overloaded
    else if preludeFunctions.contains s then .function
    else if preludeDynamic.contains s then .dynamic
    else if preludeTypes.contains s then .type
    else .unknown

/-- Whether the name `s` denotes a trait, of the program or the prelude. -/
def isTraitName (prog : Program) (s : Name) : Bool :=
  nameKind prog s == .trait

/-- Whether the type `t` is a trait written as a type. -/
def isTraitTy (prog : Program) : Ty → Bool
  | .struct s => isTraitName prog s
  | _ => false

/-- The type, the function or the trait that the type `s` gives parameters,
such as `T` in `T[0]`, and the error of its brackets when it takes none: one
parameter too many, and for a trait and for `None` no subscript at all (#1597). -/
def needlessBrackets (prog : Program) (s : Name) : Option (Name × CheckError) :=
  match s.splitOn "[" with
  | "None" :: _ :: _ => some ("None", .notAList .noneType)
  | x :: _ :: _ => if !s.endsWith "]" then none else match nameKind prog x with
    | .type | .function => some (x, .arityMismatch x 0 1)
    | .trait => some (x, .notAList (.struct x))
    | _ => none
  | _ => none

/-- The error of a compile-time value given as a type argument whose
parameter's type is `AnyType`, as each argument of `List` and the element
argument of `Array` are (#1596): "'List' parameter 'T' has 'AnyType' type,
but value has type …". A type value has no type in the core calculus. -/
def typeArgumentMismatch : CheckError := .typeMismatch .unknown .unknown

/-- The error of the name `s` written where a type is expected (#1596): in
a type place (`param` false), a variable or a literal hiding it
(`hiddenTy`, `literalTy`) or a value or function is `valueAsType`, an
overloaded function `ambiguousCall`, a generic type whose parameters are
not bound `invalidType`, and a type or a trait none; as a type argument
(`param` true), a literal, a trait or any compile-time value that is not
a type is `typeArgumentMismatch`, while a variable stays `valueAsType`,
since an argument must be known at compile time before its type is
asked, and so does a value of the prelude known only when the program
runs. A name of nothing is `unknownVariable` in either place, but for one that
gives parameters to what takes none (`needlessBrackets`). -/
def nameError (prog : Program) (param : Bool) (s : Name) : Option CheckError :=
  match (Ty.struct s).hidden with
  | some x => some (if param && x.startsWith "#" then typeArgumentMismatch else hiddenTypeError x)
  | none =>
    match nameKind prog s with
    | .type => none
    | .trait => if param then some typeArgumentMismatch else none
    | .generic => some (if param then typeArgumentMismatch else .invalidType (.struct s))
    | .value | .function => some (if param then typeArgumentMismatch else .valueAsType s)
    | .overloaded => some (if param then typeArgumentMismatch else .ambiguousCall s)
    | .dynamic => some (.valueAsType s)
    | .unknown => some (((needlessBrackets prog s).map (·.2)).getD (.unknownVariable s))

/-- The error of `abi(text)` whose text names no conventions: it converts to no
value of Mojo's `CallingConvention` (#1907), or is `.x` for a member that this
does not have. -/
def abiError (text : String) : CheckError :=
  if text.startsWith "." then .unknownAttribute "CallingConvention" (text.drop 1).toString
  else .typeMismatch (.struct "CallingConvention") (.str text)

/-- The error of the steps from a value of the type `t` down to a place, in the origin of a function type's
result (#934): a struct lacks the field. -/
def stepsError (prog : Program) : Ty → List OriginStep → Option CheckError
  | .struct s, .field f :: rest => (findStruct prog s).bind fun sd => match sd.fields.lookup f with
    | some t => stepsError prog t rest
    | none => some (.unknownAttribute s f)
  | _, _ => none

/-- The error of the origin of the result `r` of a function type with the parameters `ps`, if it is a
reference (#934): each place that it names starts from a parameter with a name, and nothing else is one. -/
def placesError (prog : Program) (ps : FnParams) (r : Ty) : Option CheckError :=
  (referenceResult? r).bind fun (os, _) => os.findSome? fun o =>
    match ps.formals.zip ps.types |>.find? (bareName ·.1.name == o.root) with
    | some (_, t) => stepsError prog t o.steps
    | none => some (.unknownVariable o.root)

mutual
/-- Resolve names in source order. A later hidden name must not take
precedence over an earlier unknown type or duplicate parameter (#1410).
The element type of a list, an array or a tuple is a type argument
(`param`). An `abi` that names no conventions comes before the names of its
function type (#1907). The tuple of types `(A, B)` is a value where a type is expected,
and fits no initializer of the argument's type (#1332). -/
def annotationErrorIn (prog : Program) (param : Bool) : Ty → Option CheckError
  | .struct s => nameError prog param s
  | .listIter (.struct "$text") _ => none
  | .list .unknown | .array .unknown _ => some typeArgumentMismatch
  | .list u | .listIter u _ | .array u _ => annotationErrorIn prog true u
  | .fn _ _ (.abi text) => some (abiError text)
  | .fn ps r effect =>
    if let some g := appliedGeneric? r then
      if g == tupleOfTypes then some (if param then .noMatchingInit .unknown else .valueAsType g)
      else if g == "Span" || g == "Pointer" then some (.arityMismatch g 2 ps.types.length)
      else match typeSlots? g with
        -- The names of the arguments come before their number.
        | some slots =>
          let unknown := if ps.types.length > slots.length then (argumentError prog ps).filter (· matches .unknownVariable _) else none
          unknown <|> slotError prog g (neededSlots slots) 0 slots ps
        | none =>
        let known := if g == "Array" then some 2 else if g == "List" || g == "Optional" then some 1 else libraryArity g
        match known.filter (· != ps.types.length), argumentError prog ps with
        | some _, some e@(.unknownVariable _) => some e
        | some n, _ => some (.arityMismatch g n ps.types.length)
        | none, e => e
    else if isIndexInvalid ps effect then some (.invalidType r)
    else paramNameError prog [] ps <|> placesError prog ps r <|> annotationErrorIn prog false r
  | _ => none

/-- The error of the first argument of an applied type (`appliedTy`) that is
no type, `None` among them. -/
def argumentError (prog : Program) : FnParams → Option CheckError
  | .nil => none
  | .cons _ _ t ps =>
    (if t == .unknown then some typeArgumentMismatch else annotationErrorIn prog true t) <|>
      argumentError prog ps

/-- The first error of the arguments of the generic type `g` of the library, with
the parameters `slots` left after `n` arguments, and `least` needed (`typeSlots?`):
one too many, then one that does not fit, or at last one that is missing. -/
def slotError (prog : Program) (g : Name) (least n : Nat) : List TypeSlot → FnParams → Option CheckError
  | _, .nil => if n < least then some (.arityMismatch g least n) else none
  | [], .cons .. => some (.arityMismatch g n (n + 1))
  | slot :: slots, .cons _ _ t ps =>
    if ps.types.length > slots.length then some (.arityMismatch g (n + 1 + slots.length) (n + 1 + ps.types.length)) else
    let own : Option CheckError := match slot with
      | .type => if t == .unknown then some typeArgumentMismatch else annotationErrorIn prog true t
      | .number => if (typeNumber? t).isSome then none else if t matches .struct _ then annotationErrorIn prog true t else some typeArgumentMismatch
      | .hasher => if t matches .struct _ then annotationErrorIn prog true t else some typeArgumentMismatch
    own <|> slotError prog g least (n + 1) slots ps

/-- Each parameter's type precedes its name. Repetition is local to the
function type, even inside another parameter's type. -/
def paramNameError (prog : Program) (seen : List Name) : FnParams → Option CheckError
  | .nil => none
  | .cons x _ t ps =>
    annotationErrorIn prog false t <|> match typeParamName? x with
      | none => paramNameError prog seen ps
      | some n => if seen.contains n then some (.duplicate n) else paramNameError prog (n :: seen) ps
end

/-- The error of a name in the type `t` written in a type place
(`annotationErrorIn`). -/
def annotationError (prog : Program) (t : Ty) : Option CheckError :=
  annotationErrorIn prog false t

mutual
/-- Whether a function type in this annotation has an unnamed parameter
after a named one, or one that takes an argument other than by position
alone (#1740). This is decided before resolving names (#1409). -/
def badParamOrder : Ty → Bool
  | .list u | .listIter u _ | .array u _ => badParamOrder u
  | .fn ps r effect =>
    !isIndexInvalid ps effect && (badOrderInParams false ps || badParamOrder r)
  | _ => false

/-- Each nested function type starts with its own parameter list. -/
def badOrderInParams (named : Bool) : FnParams → Bool
  | .nil => false
  | .cons x _ t ps =>
    let p := typeFormal x
    (p.name == "" && (named || p.kind == .regular || p.kind == .keyword)) || badParamOrder t ||
      badOrderInParams (p.name != "") ps
end

/-- The error of a type that no value may have, first for parameter order,
then for the first hidden, unknown or repeated name (`annotationError`). -/
def typeNameError (prog : Program) (t : Ty) : Option CheckError :=
  if badParamOrder t then some (.invalidType t) else
  annotationError prog t

/-- The first repeated name in one function type's parameter list.
Unnamed parameters bind nothing. -/
def repeatedParam (seen : List Name) : FnParams → Option Name
  | .nil => none
  | .cons x _ _ ps => match typeParamName? x with
    | none => repeatedParam seen ps
    | some x => if seen.contains x then some x else repeatedParam (x :: seen) ps

/-- The error of a parameter, a result or a variable declared with the
type `t`, which no value may have: `valueAsType` when a variable hides a
name in it, `unknownVariable` when it names a struct that the program does
not declare, `duplicate` for repeated parameter names in a function type,
`arityMismatch` for functions with a `ref` parameter, whose origin nothing
gives (`takesReference`), and a list or an array of them, and `invalidType` otherwise. -/
def typeError (prog : Program) (t : Ty) : CheckError :=
  let held := match t with
    | .list u | .array u _ => u
    | _ => t
  (typeNameError prog t).getD (if takesReference held then .arityMismatch "def" 1 0 else .invalidType t)

end MojoGrimoire.Check
