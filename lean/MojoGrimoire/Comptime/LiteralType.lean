import MojoGrimoire.Comptime.Scope
import MojoGrimoire.Print.Source

/-!
The types of literals (#1946).

`type_of(3)` is `IntLiteral[3]`, a type with the one value `3`. A variable of
such a type is a name for the literal: a use of it is one of the literal, and
an assignment must assign the same one. As the value of a type parameter, and
as the type of the elements of a list, a literal type becomes the ordinary one
(`tests/sweep/type-of/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The text of a string literal, or of several joined with `+`. -/
def literalText? : Expr → Option String
  | .str s => some s
  | .binary .add a b => return (← literalText? a) ++ (← literalText? b)
  | _ => none

/-- The names of the types of literals. -/
def literalTypes : List Name := ["IntLiteral", "FloatLiteral", "StringLiteral"]

/-- The type of the literal `e`, whose one value is `e`: `IntLiteral[3]`. -/
def literalType? (e : Expr) : Option Ty :=
  let named (s : Name) (e : Expr) : Ty := .struct (s ++ "[" ++ Print.exprText 0 e ++ "]")
  match e with
  | .str _ => some (named "StringLiteral" e)
  | _ => match plainNorm e with
    | .int none p => p.const?.map fun n => named "IntLiteral" (.int n)
    | .float x => some (named "FloatLiteral" (.num (.literal x)))
    | _ => none

/-- The type of the function `g` of the program, whose one value is `g`. -/
def functionType (g : Name) : Ty :=
  -- The function that stands for one of the prelude (`MojoGrimoire.Parse.libraryValue`) has the type of that one.
  .struct s!"FunctionLiteral[{(g.dropSuffix? "__value").elim g (·.toString)}]"

/-- The function of the program whose type is `t`, if it is the type of one (`functionType`). -/
def typedFunction? (t : Ty) : Option Name := match t with
  | .struct s => (s.dropPrefix? "FunctionLiteral[").bind fun rest => (rest.toString.dropSuffix? "]").map (·.toString)
  | _ => none

/-- The type of `None`, which is another one than `NoneType`. -/
def typeOfNone : Ty := functionType "None"

/-- The type `t`, or the one that a variable, an argument, a result or an element has
where the type of `None` is written: `NoneType`, to which `None` converts. -/
def heldType (t : Ty) : Ty := if t == typeOfNone then .noneType else t

/-- Whether the value `e` is `None`, or a variable that holds it with its own type, as
`Scope.seen` tells (`Scope.withNone`). -/
def hasTypeOfNone (sc : Scope) : Expr → Bool
  | .place (.var x) | .copy (.var x) | .transfer (.var x) => x == "None" || (sc.seen.lookup x).any (·.1 == typeOfNone)
  | _ => false

/-- The scope `sc` where the variable `x` holds `None` with its own type, if `holds`, or
another value. -/
def Scope.withNone (sc : Scope) (x : Name) (holds : Bool) : Scope :=
  { sc with seen := if holds then (x, typeOfNone, []) :: sc.seen else sc.seen.filter fun (y, t, _) => y != x || t != typeOfNone }

/-- Whether `t` is the type of one function. -/
def isFunctionType : Ty → Bool
  | .struct s => s.startsWith "FunctionLiteral["
  | _ => false

/-- Whether `t` is the type of a literal, or of one function. -/
def isLiteralType : Ty → Bool
  | .struct s => ("FunctionLiteral" :: literalTypes).any fun l => s.startsWith (l ++ "[")
  | _ => false

/-- The one value of the literal type `t`. -/
def literalOf? (t : Ty) : Option Expr := do
  let .struct s := t | none
  let l ← literalTypes.find? fun l => s.startsWith (l ++ "[")
  let toks ← (lex ((s.drop (l.length + 1)).dropEnd 1).toString).toOption
  let (e, _) ← ((expr 100).run { toks, lines := [], bodies := [] }).toOption
  pure e

/-- The type `t`, or the ordinary type that a literal type becomes as the
value of a type parameter: `List[type_of(3)]` is `List[Int]`. -/
def ordinaryType (t : Ty) : Ty :=
  match t with
  | .struct s =>
    if s.startsWith "IntLiteral[" then .int
    else if s.startsWith "FloatLiteral[" then .num (.float .float64)
    else if s.startsWith "StringLiteral[" then .string
    else t
  | t => t

/-- The type of an element of a list or of another generic type, where `t` is written. -/
def elementType (t : Ty) : Ty := heldType (ordinaryType t)

/-- Whether the literal or the function `e` is the value of the literal type `t`. -/
def isValueOf (e : Expr) (t : Ty) : Bool :=
  literalType? e == some t || match e with
    | .place (.var g) => functionType g == t
    | _ => false

/-- A type of which nothing is known but that it has the traits `ks`, always the
same for the text `key`. -/
def unknownType (key : String) (ks : List Name := []) : M Ty := do
  let st ← get
  if let some x := st.instances.lookup key then return .struct x
  let sd := archetype st.out "reflect" s!"field{st.instances.length}" ks
  set { st with instances := (key, sd.name) :: st.instances
                out := { st.out with structs := st.out.structs ++ [sd] } }
  return .struct sd.name

/-- Creates a value of the literal type `t`. It has one value, which no
argument makes. -/
def madeLiteral (sc : Scope) (t : Ty) (args : List Expr) : M Expr := do
  match literalOf? t, args with
  | some e, [] => pure e
  | _, _ => reject sc (.noMatchingInit t)

/-- Whether the expression `e` holds a `type_of(…)`. -/
def asksForType (e : Expr) : Bool := ((Print.exprText 0 e).splitOn (typeOfWord ++ "(")).length > 1

/-- The type of a parameter or a result, of which a literal type is outside the
subset. -/
def storedType (t : Ty) : M Ty := do
  let t := heldType t
  if isLiteralType t then outside "a parameter, a field or a result of the type of a literal"
  pure t

/-- The type of the field `f` of the struct `x` of the program, declared as `sd`,
where `t` is written. One of a literal type stands as a variable of the ordinary
type, to which only the literal is assigned (`literalPlace?`). -/
def storedField (x : Name) (sd : StructDecl) (f : Name) (t : Ty) : M Ty := do
  if sd.fieldwiseInit || (literalOf? t).isNone then return ← storedType t
  modify fun st => { st with literals := ((x, f), t) :: st.literals }
  pure (ordinaryType t)

/-- The type of the field `f` of a struct, where `t` is written and `ty` reads a
type. The list that has what a case of a `union` holds (`isCaseField`) is not
written, so what is in it is read as a type that stands for itself. -/
def readFieldTy (ty : Ty → M Ty) (f : Name) : Ty → M Ty
  | .list u => if isCaseField f then .list <$> ordinaryType <$> ty u else ty (.list u)
  | t => ty t

end MojoGrimoire.Comptime
