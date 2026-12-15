import MojoGrimoire.Check.Errors

/-!
Name resolution in type annotations. Resolve struct names against the
program and check the names bound by each function type independently.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The struct named `s`, if the program declares one. -/
def findStruct (prog : Program) (s : Name) : Option StructDecl :=
  prog.structs.find? (·.name == s)

/-- A handler always receives the built-in error, even in a program
with its own declaration named `Error`. -/
def errorTy (prog : Program) : Ty :=
  .struct (if (findStruct prog "Error").isSome then "Error$builtin" else "Error")

mutual
/-- The name of the struct that the type `t` names and the program does not
declare, itself or through its lists, arrays and function types, if any
(#237, #418). A name that a variable hides is not one of them: the type is
then `valueAsType` (`Ty.hidden`). -/
def unknownTyName (prog : Program) : Ty → Option Name
  | .struct s => if Ty.struct s == errorTy prog || (findStruct prog s).isSome then none else some s
  | .list t | .array t _ => unknownTyName prog t
  | .fn ps r _ => unknownParamsName prog ps <|> unknownTyName prog r
  | .int | .bool | .str | .noneType | .unknown => none

/-- The first struct that the types of the parameters `ps` of a function
type name and the program does not declare, if any. -/
def unknownParamsName (prog : Program) : FnParams → Option Name
  | .nil => none
  | .cons _ _ t ps => unknownTyName prog t <|> unknownParamsName prog ps
end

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
  | "$indexArray" => .noMatchingMethod "__getitem_param__"
  | "$indexBool" => .notAList .bool
  | "$indexNone" => .notAList .noneType
  | "$callInt" => .missingMethod .int "__call__"
  | _ =>
    if x.startsWith "$indexStruct:" then .notAList (.struct (x.drop "$indexStruct:".length).toString)
    else if x.startsWith "$setterOnly:" then
      .missingMethod (.struct (x.drop "$setterOnly:".length).toString) "__getitem__"
    else .valueAsType x

mutual
/-- Whether a function type in this annotation has an unnamed parameter
after a named one. This is decided before resolving names (#1409). -/
def badParamOrder : Ty → Bool
  | .list u | .array u _ => badParamOrder u
  | .fn ps r _ => badOrderInParams false ps || badParamOrder r
  | _ => false

/-- Each nested function type starts with its own parameter list. -/
def badOrderInParams (named : Bool) : FnParams → Bool
  | .nil => false
  | .cons x _ t ps =>
    (named && x.isNone) || badParamOrder t || badOrderInParams x.isSome ps
end

/-- The error of a type that no value may have, first for parameter order,
then for a name in it that names no type of the program:
`hiddenTypeError` when a variable hides the name
(`Ty.hidden`), and `unknownVariable` when it names a struct that the program
does not declare (#237). -/
def typeNameError (prog : Program) (t : Ty) : Option CheckError :=
  if badParamOrder t then some (.invalidType t) else
  match t.hidden with
  | some x => some (hiddenTypeError x)
  | none => (unknownTyName prog t).map .unknownVariable

/-- The first repeated name in one function type's parameter list.
Unnamed parameters bind nothing. -/
def repeatedParam (seen : List Name) : FnParams → Option Name
  | .nil => none
  | .cons none _ _ ps => repeatedParam seen ps
  | .cons (some x) _ _ ps => if seen.contains x then some x else repeatedParam (x :: seen) ps

mutual
/-- A repeated parameter name in a function type within the type `t`.
Each function type introduces its own names. -/
def repeatedInTy : Ty → Option Name
  | .list t | .array t _ => repeatedInTy t
  | .fn ps r _ => repeatedParam [] ps <|> repeatedInParams ps <|> repeatedInTy r
  | _ => none

/-- A repeated name within one of the parameter types. -/
def repeatedInParams : FnParams → Option Name
  | .nil => none
  | .cons _ _ t ps => repeatedInTy t <|> repeatedInParams ps
end

/-- The error of a parameter, a result or a variable declared with the
type `t`, which no value may have: `valueAsType` when a variable hides a
name in it, `unknownVariable` when it names a struct that the program does
not declare, `duplicate` for repeated parameter names in a function type,
and `invalidType` otherwise. -/
def typeError (prog : Program) (t : Ty) : CheckError :=
  (typeNameError prog t <|> (repeatedInTy t).map CheckError.duplicate).getD (.invalidType t)

end MojoGrimoire.Check
