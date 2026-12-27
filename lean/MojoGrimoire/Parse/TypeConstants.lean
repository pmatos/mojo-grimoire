import MojoGrimoire.Check.NamedValues
import MojoGrimoire.Core.TextConstants
import MojoGrimoire.Core.TypeValue
import MojoGrimoire.Core.Moves
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.TrivialFlags
import MojoGrimoire.Parse.TupleTypes

/-!
What a type alone gives, named on the type or on a value of it (#982, #1036):
the flags `__unsafe_is_trivially_copyable`, `__unsafe_is_trivially_movable` and
`__unsafe_is_trivially_deinitable`, the bounds of `Bool`, and the types that a
list or an array names. The flags are in `Parse/TrivialFlags`. The value is not read, only its type is.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type that the member `m` of the generic type of the library `s` names: a parameter of it, such as
`K` of `Dict[K, V]`, or a type of its own. The type without its arguments has none. -/
def namedPart? (prog : Program) (s m : Name) : Option Name := do
  guard (!lacksParameters s .type)
  guard ((← namedMembers? prog s).kind? m == some .type)
  let first := match genericOf? s, m with
    | some "Dict", "V" => some 1
    | _, "K" | _, "T" | _, "V" | _, "Element" | _, "ElementType" => some 0
    | _, _ => none
  let part := do Print.tyText (← (← appliedArguments prog s)[← first]?)
  part.getD (s ++ "." ++ m)

/-- What the member `m` of the type `t` is where the type alone gives it. -/
def typeConstant? (prog : Program) (t : Ty) (m : Name) : Option (Expr × Option Ty) :=
  let named (x : Name) : Option (Expr × Option Ty) := some (.call (typeValueName x) [], some (.struct (typeValueName x)))
  if triviallyFlags.contains m then (triviallyFlag prog m (prog.structs.length + 20) t).map (.bool ·, some .bool)
  else match t, m with
    | .bool, "MIN" | .bool, "min" => some (.bool false, some .bool)
    | .bool, "MAX" | .bool, "max" => some (.bool true, some .bool)
    | .array u _, "T" | .array u _, "type" | .list u, "T" => named (Print.tyText u)
    | .array .., "device_type" => named (Print.tyText t)
    | .list u, "_PointerType" => named (Print.tyText (elementPointer u))
    | .array .., "IteratorType" | .array .., "IteratorOwnedType"
    | .list _, "IteratorType" | .list _, "IteratorOwnedType" | .list _, "_InteriorOrigin" => named (Print.tyText t ++ "." ++ m)
    | .listIter u (.pointer ..), "T" => named (Print.tyText u)
    | .listIter _ (.pointer .changing _), "mut" => some (.bool true, some .bool)
    | .listIter _ (.pointer .reading _), "mut" => some (.bool false, some .bool)
    | .str _, "value" | .listIter (.struct "$text") _, "_kgen_niched_field_name" => named literalValueName
    | .listIter (.struct "$text") _, "origin" => named originValueName
    -- What a view may do is known where its type says it.
    | .listIter u (.view .changing), "mut" => if u == .struct "$text" then none else some (.bool true, some .bool)
    | .listIter u (.view .reading), "mut" => if u == .struct "$text" then none else some (.bool false, some .bool)
    | .listIter u (.view _), _ =>
      if isTextSpan t then none else if m == "T" then named (Print.tyText u)
      else if viewMembers.types.contains m then named (Print.tyText t ++ "." ++ m) else none
    | .string, "ConversionToPythonErrorType" | .str _, "ConversionToPythonErrorType" => named "Error"
    | .string, "_InteriorOrigin" => named "String._InteriorOrigin"
    | .string, m => (textNumber? m).map fun n => (.int n, some .int)
    | .str _, "_From" => named "StringLiteral[_get_kgen_string[_]()]"
    -- The memory of a `Variant` has a type that cannot be printed or copied.
    | .struct s, "_storage" => if genericOf? s == some "Variant" then named (methodValueOf s m) else none
    | .struct s, m => (namedPart? prog s m).bind named
    | _, _ => none

/-- `typeConstant?` for the place `p`, a member of a variable, a field of one, a literal of a text, or
the name of a type that no variable hides. -/
def TyEnv.typeConstant (prog : Program) (env : TyEnv) : Place → Option (Expr × Option Ty)
  | .field (.var x) m => do
    let t ← match env.lookup x with
      | some t => some t
      | none =>
        if (findStruct prog x).isSome || (preludeTypes.contains x || x == "List") && builtinName prog x then some (Core.namedTy x)
        else if openTypes.contains (genericHead x) then (appliedArguments prog (tupleName [x])).bind (·.head?) else none
    typeConstant? prog t m
  | .field (.deref _ (.str s)) m => typeConstant? prog (.str s) m
  | .field q m => do
    guard q.isPath
    typeConstant? prog (← env.placeTy prog q) m
  | _ => none

/-- The kind of the member that the place `p` names on a type of the library, where
no variable hides its name. -/
def TyEnv.namedKind (prog : Program) (env : TyEnv) : Place → Option MemberKind
  | .field (.var x) m => do
    guard ((env.lookup x).isNone && (builtinName prog (genericHead x) || (findStruct prog x).any isLibraryDType))
    let kind ← typeKind? prog x m
    guard (kind != .field && !lacksParameters x kind)
    pure kind
  | _ => none

/-- A member named on a type, whose value the model does not have, as a value of a
type of its own (`typeValueName`), which lacks fields and methods and is not
printable. One of several methods of a name is `ambiguousCall`. -/
def TyEnv.typeMemberValue (prog : Program) (env : TyEnv) (p : Place) : Option (Expr × Option Ty) := do
  let .field (.var x) m := p | none
  if m == "__init__" && (env.lookup x).isNone && (findStruct prog x).any (!·.trait) then return (.funRef (ambiguousName m), none)
  match ← env.namedKind prog p with
  | .overloaded => some (.funRef (ambiguousName m), none)
  | .constrained | .constant | .field => none
  | .method =>
    if x == "String" && m == "__len__" then none
    else some (named (methodValueOf x m))
  | .type => some (named (x ++ "." ++ m))
where
  /-- The value of the type of the name `x` (`typeValueName`). -/
  named (x : Name) : Expr × Option Ty := (.call (typeValueName x) [], some (.struct (typeValueName x)))

/-- The value of a method with parameters of its own (`parametricMethods`) that the place `p` names on
a generic type of the library with its arguments. -/
def TyEnv.parametricValue (prog : Program) (env : TyEnv) (p : Place) : Option (Expr × Option Ty) := do
  let .field (.var x) m := p | none
  guard (x.contains '[' && (parametricMethods (genericHead x)).contains m)
  env.typeMemberValue prog p

/-- Whether the place `p` is a member named on a type of the library: neither an
assignment nor a transfer reads its value. -/
def TyEnv.namesMember (prog : Program) (env : TyEnv) (p : Place) : Bool := (env.namedKind prog p).isSome

/-- What the call `f(args)` is outside the subset, where the variable `f` keeps a method
of a type of the library: the model has no result for it. -/
def TyEnv.keptCallOutside (env : TyEnv) (f : Name) (args : List Expr) : Option String := do
  guard !args.isEmpty
  some s!"a call of `{← heldMethod? (← env.lookup f)}` through a variable"

/-- What the use of the member `m` of the name `p` of a type is, when the model
does not have the value: a call that has a value to work on, and what only some
instances of the type have. A call is one with `args` arguments. -/
def TyEnv.typeMemberOutside (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : Option Nat) : Option String := do
  let .var x := p | none
  let flag := (env.lookup x).isNone && (findStruct prog x).any fun sd => triviallyFlags.contains m && (implicitMembers sd).contains m
  guard !(x == "String" && m == "__len__")
  let kind ← if flag then some MemberKind.constant else env.namedKind prog (.field p m)
  if let some n := args then
    guard (kind.isMethod && !(x == "List" && kind == .overloaded) &&
      (n != 0 || x != "List" && ["__init__", "__len__", "get_type_name", "niche_count"].contains m))
  some s!"the member `{m}` of the type `{x}`"

end MojoGrimoire.Parse
