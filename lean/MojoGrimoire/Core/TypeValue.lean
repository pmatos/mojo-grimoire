import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Number
import MojoGrimoire.Core.TextView

/-!
The names of types used as values (#1597).

The name of a type, and that of a module, may stand where a value is expected, as in `_ = Int`. It is
then a value of a type of its own, written `AnyStruct[Int]`, that has no
fields, no methods and no traits. So whatever a program does with it is checked
as the same use of a value of any other type.
-/

namespace MojoGrimoire.Core

/-- The names of the prelude that stand for an origin. Each is a value, of the one type that
origins have, which a variable keeps and nothing reads. -/
def originValues : List Name :=
  ["AnyOrigin", "ImmAnyOrigin", "ImmStaticOrigin", "ImmUnsafeAnyOrigin", "ImmUnsafeUntrackedOrigin", "ImmUntrackedOrigin",
   "ImmutAnyOrigin", "MutAnyOrigin", "MutUnsafeAnyOrigin", "MutUnsafeUntrackedOrigin", "MutUntrackedOrigin", "UnsafeAnyOrigin",
   "UnsafeUntrackedOrigin", "UntrackedOrigin"]

/-- The type of the value that the name of the type `x` is, or that an origin named `x` is. -/
def typeValueName (x : Name) : Name := "AnyStruct[" ++ (if originValues.contains x then "AnyOrigin" else x) ++ "]"

/-- The type whose name is a value of the type `s`, if there is one
(`typeValueName`). -/
def typeValue? (s : Name) : Option Name :=
  if s.startsWith "AnyStruct[" && s.endsWith "]" then some ((s.drop 10).dropEnd 1).toString else none

/-- The type `List[t]._PointerType`, of the pointer that a list keeps its elements
by (#1224). No place gives such a pointer: its origin is not tracked. -/
def elementPointer (t : Ty) : Ty := .listIter t (.pointer .changing .untracked)

/-- What names the type of the member `value` of a literal of a text (#238): it is no value of a type's name,
and no program can write it. -/
def literalValueName : Name := "!kgen.string"

/-- What names the type of the member `origin` of a view of a text, which is a value too (#1820). -/
def originValueName : Name := "!origin"

/-- Whether the type that `x` names is that of a value which a member of a text gives, or of an origin of the prelude,
which a variable may hold, and not that of the name of a type. -/
def isMemberValue (x : Name) : Bool := x == literalValueName || x == originValueName || originValues.contains x

/-- The type that the name `x` names. -/
def namedTy (x : Name) : Ty :=
  match x with
  | "Bool" => .bool
  | "String" => .string
  | "NoneType" => noneTy
  | x => ((NumTy.ofName? x).map Ty.num).getD (.struct x)

/-- The type whose name is a value of the type `t`, if there is one. What the member `value` of a literal
is has a type of the same kind, but is a value (`isMemberValue`). -/
def typeValueOf? : Ty → Option Ty
  | .struct s => ((typeValue? s).filter (!isMemberValue ·)).map namedTy
  | _ => none

/-- The name that stands for the method `m` of the library's type `x` where a value
is expected (`typeValueName`). Unlike the name of a type, a method is a value that a
variable keeps, as a function is. No module of the library is named `method`. -/
def methodValueOf (x m : Name) : Name := "method." ++ x ++ "." ++ m

/-- The method that the name `x` stands for, if it is one of `methodValueOf`. -/
def methodValue? (x : Name) : Option Name :=
  if x.startsWith "method." then some (x.drop 7).toString else none

/-- The method of a type of the library whose value has the type `t`, if there is one
(`methodValueOf`). -/
def heldMethod? : Ty → Option Name
  | .struct s => (typeValue? s).bind methodValue?
  | _ => none

/-- Whether `t` is the type of the value that the name of a type is. -/
def isTypeValueTy (t : Ty) : Bool := (typeValueOf? t).isSome && (heldMethod? t).isNone

/-- The text of the generic type `g` with none of its parameters given, which
the name `g` alone stands for as a value. -/
def openTypeName (g : Name) : Name := g ++ "[_]"

/-- The generic type whose name alone, without its parameters, is a value of the
type `t`, if there is one. Such a value fits less than that of a whole type. -/
def openTypeValue? (t : Ty) : Option Name :=
  match typeValueOf? t with
  | some (.struct s) => if s.endsWith "[_]" then some (s.dropEnd 3).toString else none
  | _ => none

/-- The name that stands for the function `f` where a value is expected and `f` has parameters in brackets
that nothing gives: a value of a type of its own, which no variable keeps (`typeValueName`). No module of the
library is named `function`. -/
def openFunctionName (f : Name) : Name := openTypeName ("function." ++ f)

/-- The function whose name alone, without its parameters, is a value of the type `t`, if there is one
(`openFunctionName`). -/
def openFunction? (t : Ty) : Option Name :=
  (openTypeValue? t).bind fun x => if x.startsWith "function." then some (x.drop 9).toString else none

/-- The text of the type written with its parameters, `List[Int]`, whose name is
a value of the type `t`, if there is one. -/
def wholeTypeValue? (t : Ty) : Option Name :=
  match typeValueOf? t with
  | some (.struct s) => if s.endsWith "]" && !s.endsWith "[_]" then some s else none
  | _ => none

/-- The operators that the generic types of the library have, by the type's name,
and whether a `for` goes through them, for the uses of the name of such a type
as a value. -/
def genericMethods : List (Name × List Name) :=
  let arithmetic := ["__add__", "__sub__", "__mul__", "__truediv__", "__floordiv__", "__mod__", "__pow__", "__neg__", "__bool__"]
  [("List", ["__bool__", "__add__", "__mul__", "__iter__", "__contains__"]), ("Optional", ["__bool__", "__iter__"]),
   ("Array", ["__iter__", "__contains__"]), ("Dict", ["__bool__", "__or__", "__iter__", "__contains__"]),
   ("Set", ["__contains__"]), ("Tuple", ["__contains__"]), ("SIMD", arithmetic),
   ("Counter", ["__bool__", "__add__", "__sub__", "__neg__", "__iter__"])]

/-- Those of them that the type `x` of the library has, all of whose parameters
are given: `List[Int]`. -/
def libraryMethods (x : Name) : List Name :=
  match x.splitOn "[" with
  | g :: _ :: _ => if x.endsWith "[_]" then [] else (genericMethods.lookup g).getD []
  | _ => []

/-- The callee of the call that a `for` makes of its iterable `e`, where the
type `t` of `e` has no `__iter__`: it names the type, as written `s`. -/
def missingIter (s : String) : Name := s ++ ".$iter"

/-- The name that stands for the module of the path `path` where a value is
expected, without the dots, which would name a member. No file can write it. -/
def moduleValueName (path : String) : Name := "$module$" ++ path.replace "." "/"

/-- Whether `x` stands for a module (`moduleValueName`). -/
def isModuleName (x : Name) : Bool := x.startsWith "$module$"

/-- Whether the value of the type `t` is an origin that takes parameters, the member `_InteriorOrigin`
of a list or a `String`: it exists at compile time alone. -/
def isOriginGenerator (t : Ty) : Bool :=
  match t with
  | .struct s => (typeValue? s).any (·.endsWith "._InteriorOrigin")
  | _ => false

/-- The struct that declares the type of the value that the name of the type
`x` is. That of a method (`methodValueOf`) has the traits of a function. The member
`value` of a literal and an origin are copied as a number is, and used by value. -/
def typeValueDecl (x : Name) : StructDecl :=
  let value := isMemberValue x || (methodValue? x).isSome
  { name := typeValueName x, fields := [], copying := if value then .implicit else .none, fieldwiseInit := true
    conformances := if value then ["TrivialRegisterPassable"] else []
    registerPassable := value, init := none, deinit := none, methods := [] }

end MojoGrimoire.Core
