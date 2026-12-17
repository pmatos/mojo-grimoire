import MojoGrimoire.Check.Errors
import MojoGrimoire.Core.RangeType

/-!
Name resolution in type annotations. Resolve struct names against the
program and check the names bound by each function type independently.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The struct named `s`. For a construction, the second overload name
selects the fieldwise initializer beside an explicit one (#1405). Retain
the declared struct name and expose only the selected initializer. A
source identifier cannot contain `$`. -/
def findStruct (prog : Program) (s : Name) : Option StructDecl :=
  if s.endsWith "$1" then do
    let base := baseName s
    let sd ← prog.structs.find? (·.name == base)
    guard (sd.fieldwiseInit && sd.init.isSome)
    return { sd with init := none }
  else prog.structs.find? (·.name == s)

/-- A handler always receives the built-in error, even in a program
with its own declaration named `Error`. -/
def errorTy (prog : Program) : Ty :=
  .struct (if (findStruct prog "Error").isSome then "Error$builtin" else "Error")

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
  | _ => none

/-- Carry a malformed type from a callee's signature to the point
of lookup, without splicing its parameter list into the caller's.
The private parameter name cannot occur in source, and its type is
itself invalid. The result holds the original error payload. -/
def indexInvalidType (t : Ty) : Ty :=
  .fn (.cons (some "$index") .read (hiddenTy "$invalid") .nil) t false

def isIndexInvalid (ps : FnParams) (raises : Bool) : Bool :=
  Ty.fn ps .unknown raises == indexInvalidType .unknown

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

mutual
/-- Resolve names in source order. A later hidden name must not take
precedence over an earlier unknown type or duplicate parameter (#1410). -/
def annotationError (prog : Program) : Ty → Option CheckError
  | .struct s =>
    match (Ty.struct s).hidden with
    | some x => some (hiddenTypeError x)
    | none =>
      if Ty.struct s == errorTy prog || (dataStruct prog s).isSome then none else some (.unknownVariable s)
  | .list u | .listIter u _ | .array u _ => annotationError prog u
  | .fn ps r raises =>
    if isIndexInvalid ps raises then some (.invalidType r)
    else paramNameError prog [] ps <|> annotationError prog r
  | _ => none

/-- Each parameter's type precedes its name. Repetition is local to the
function type, even inside another parameter's type. -/
def paramNameError (prog : Program) (seen : List Name) : FnParams → Option CheckError
  | .nil => none
  | .cons x _ t ps =>
    annotationError prog t <|> match x with
      | none => paramNameError prog seen ps
      | some n => if seen.contains n then some (.duplicate n) else paramNameError prog (n :: seen) ps
end

mutual
/-- Whether a function type in this annotation has an unnamed parameter
after a named one. This is decided before resolving names (#1409). -/
def badParamOrder : Ty → Bool
  | .list u | .listIter u _ | .array u _ => badParamOrder u
  | .fn ps r raises =>
    !isIndexInvalid ps raises && (badOrderInParams false ps || badParamOrder r)
  | _ => false

/-- Each nested function type starts with its own parameter list. -/
def badOrderInParams (named : Bool) : FnParams → Bool
  | .nil => false
  | .cons x _ t ps =>
    (named && x.isNone) || badParamOrder t || badOrderInParams x.isSome ps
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
  | .cons none _ _ ps => repeatedParam seen ps
  | .cons (some x) _ _ ps => if seen.contains x then some x else repeatedParam (x :: seen) ps

/-- The error of a parameter, a result or a variable declared with the
type `t`, which no value may have: `valueAsType` when a variable hides a
name in it, `unknownVariable` when it names a struct that the program does
not declare, `duplicate` for repeated parameter names in a function type,
and `invalidType` otherwise. -/
def typeError (prog : Program) (t : Ty) : CheckError :=
  (typeNameError prog t).getD (.invalidType t)

end MojoGrimoire.Check
