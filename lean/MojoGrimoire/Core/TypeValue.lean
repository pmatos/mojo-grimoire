import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Number

/-!
The names of types used as values (#1597).

The name of a type, and that of a module, may stand where a value is expected, as in `_ = Int`. It is
then a value of a type of its own, written `AnyStruct[Int]`, that has no
fields, no methods and no traits. So whatever a program does with it is checked
as the same use of a value of any other type.
-/

namespace MojoGrimoire.Core

/-- The type of the value that the name of the type `x` is. -/
def typeValueName (x : Name) : Name := "AnyStruct[" ++ x ++ "]"

/-- The type whose name is a value of the type `s`, if there is one
(`typeValueName`). -/
def typeValue? (s : Name) : Option Name :=
  if s.startsWith "AnyStruct[" && s.endsWith "]" then some ((s.drop 10).dropEnd 1).toString else none

/-- The type `List[t]._PointerType`, of the pointer that a list keeps its elements
by (#1224). No place gives such a pointer: its origin is not tracked. -/
def elementPointer (t : Ty) : Ty := .listIter t (.pointer .changing .untracked)

/-- The type that the name `x` names. -/
def namedTy (x : Name) : Ty :=
  match x with
  | "Bool" => .bool
  | "String" => .string
  | "NoneType" => .noneType
  | x => ((NumTy.ofName? x).map Ty.num).getD (.struct x)

/-- The type whose name is a value of the type `t`, if there is one. -/
def typeValueOf? : Ty → Option Ty
  | .struct s => (typeValue? s).map namedTy
  | _ => none

/-- Whether `t` is the type of the value that the name of a type is. -/
def isTypeValueTy (t : Ty) : Bool := (typeValueOf? t).isSome

/-- The callee of the call that a `for` makes of its iterable `e`, where the
type `t` of `e` has no `__iter__`: it names the type, as written `s`. -/
def missingIter (s : String) : Name := s ++ ".$iter"

/-- The name that stands for the module of the path `path` where a value is
expected, without the dots, which would name a member. No file can write it. -/
def moduleValueName (path : String) : Name := "$module$" ++ path.replace "." "/"

/-- Whether `x` stands for a module (`moduleValueName`). -/
def isModuleName (x : Name) : Bool := x.startsWith "$module$"

/-- The struct that declares the type of the value that the name of the type
`x` is. -/
def typeValueDecl (x : Name) : StructDecl :=
  { name := typeValueName x, fields := [], copying := .none, fieldwiseInit := true
    init := none, deinit := none, methods := [] }

end MojoGrimoire.Core
