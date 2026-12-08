import MojoGrimoire.Check.Errors

/-!
What the checker looks up in a program: its structs and functions, the
fields and methods of a struct, the signature of each call and method call,
how the values of a type are copied and destroyed, and which of them
`print` can write. Inference, the checker and elaboration all read the
signatures of calls here.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The struct named `s`, if the program declares one. -/
def findStruct (prog : Program) (s : Name) : Option StructDecl :=
  prog.structs.find? (·.name == s)

/-- The name of the struct that the type `t` names and the program does not
declare, itself or through its lists and arrays, if any (#237). A name that
a variable hides is not one of them: the type is then `valueAsType`
(`Ty.hidden`). -/
def unknownTyName (prog : Program) : Ty → Option Name
  | .struct s => if (findStruct prog s).isSome then none else some s
  | .list t | .array t _ => unknownTyName prog t
  | _ => none

/-- The error of a type that no value may have, for a name in it that names
no type of the program: `valueAsType` when a variable hides the name
(`Ty.hidden`), and `unknownVariable` when it names a struct that the program
does not declare (#237). -/
def typeNameError (prog : Program) (t : Ty) : Option CheckError :=
  match t.hidden with
  | some x => some (.valueAsType x)
  | none => (unknownTyName prog t).map .unknownVariable

/-- The error of a parameter, a result or a variable declared with the
type `t`, which no value may have: `valueAsType` when a variable hides a
name in it, `unknownVariable` when it names a struct that the program does
not declare, and `invalidType` otherwise. -/
def typeError (prog : Program) (t : Ty) : CheckError :=
  (typeNameError prog t).getD (.invalidType t)

/-- Whether Mojo uses a value of type `t` by value where it would otherwise
use its location: one of `Ty.byValue`, an `Int`, a `Bool` or `None`, or a
struct that declares `TrivialRegisterPassable`. Mojo copies such a value
when it is passed to a `read` parameter, and does not move it with `^`
(#131, #217). -/
def byValueIn (prog : Program) (t : Ty) : Bool :=
  t.byValue || match t with
    | .struct s => (findStruct prog s).any (·.registerPassable)
    | _ => false

/-- The function named `f`, if the program declares one. -/
def findFun (prog : Program) (f : Name) : Option FunDecl :=
  prog.funs.find? (·.name == f)

/-- The type of the field `f` of the struct `sd`, if it has one. -/
def fieldTy (sd : StructDecl) (f : Name) : Option Ty :=
  (sd.fields.find? (·.1 == f)).map (·.2)

/-- The method named `m` of the struct `sd`, if it has one. -/
def findMethod (sd : StructDecl) (m : Name) : Option FunDecl :=
  sd.methods.find? (·.name == m)

/-- Whether the struct `sd` declares its own destructor: a `__deinit__`, or
a method `__del__`, the destructor's older name, which the pin takes as one
when it resolves the struct. The
destructor that the flow and instantiation phases call, and `__del__`
itself, are #364's. -/
def declaresDestructor (sd : StructDecl) : Bool :=
  sd.deinit.isSome || (findMethod sd "__del__").isSome

/-- Whether the field type `t` is one of those whose `@fieldwise_init`
initializer the pin crashes on when an explicit `__init__` repeats it
with `mut` (D-0016): `Int`, `Bool` or `None`, a field type that the
checker rejects before it looks for a repeat (#183). -/
def crashFieldTy (t : Ty) : Bool := t == .int || t == .bool || t == .noneType

/-- Whether the initializer `fd` of the struct `sd`, which is
`@fieldwise_init`, repeats the initializer that the compiler synthesizes,
which the compiler rejects: "'S' has an explicitly declared fieldwise
initializer" (#449). It takes `out self`, then one parameter per field, of
the field's type, in the order of the fields, whatever their names, and
returns nothing. Each of those parameters is `imm` or `var`, in any mix; or
each is `imm` or `mut` and every field is an `Int`, a `Bool` or `None`,
a shape on which the pin crashes, and which the fixed compiler rejects so
(D-0016). Any other initializer is an overload of the synthesized one. -/
def repeatsFieldwise (sd : StructDecl) (fd : FunDecl) : Bool :=
  match fd.params with
  | ⟨.out, "self", .struct s⟩ :: ps =>
    s == sd.name && fd.result == .noneType && ps.map (·.ty) == sd.fields.map (·.2) &&
      (ps.all (fun p => p.conv == .read || p.conv == .owned) ||
        (sd.fields.all (crashFieldTy ·.2) && ps.all fun p => p.conv == .read || p.conv == .mutable))
  | _ => false

/-- Whether the struct `sd` is `@fieldwise_init` and one of its
initializers repeats the synthesized one (`repeatsFieldwise`). -/
def repeatedFieldwise (sd : StructDecl) : Bool :=
  sd.fieldwiseInit && (sd.replacedInits ++ sd.init.toList).any (repeatsFieldwise sd)

/-- What a call needs to know of what it calls, Mojo's signature: the
parameter that takes the receiver of a method, `none` for a function or a
construction; the other parameters; the result; and, for a result that is a
reference, the parameters it points into, Mojo's `ref [a, b]`. `generic`
holds when the result has a generic type, an element of a list: Mojo builds
it in place whatever type it stands for. -/
structure Signature where
  self : Option Param
  params : List Param
  result : Ty
  origin : Option (List Name)
  generic : Bool

/-- The parameters of a signature, its receiver's first. -/
def Signature.allParams (sig : Signature) : List Param :=
  sig.self.toList ++ sig.params

/-- The signature of the function `fd`, or of the method `fd` with its
first parameter as the receiver. -/
def funSig (fd : FunDecl) (method : Bool) : Signature :=
  if method then ⟨fd.params.head?, fd.params.tail, fd.result, fd.origin, false⟩
  else ⟨none, fd.params, fd.result, fd.origin, false⟩

/-- The signature of the method `m` of a list of elements of type `t` when
it is called with `n` arguments. Each method takes its `self` `mut`.
`append` takes an element and gives nothing. `pop` gives an element, and
has two overloads: `pop()` takes nothing, and `pop(i)` takes an `Int`,
which the overload for any number of arguments other than zero also
takes. -/
def listMethod (t : Ty) (m : Name) (n : Nat) : Option Signature :=
  let self : Param := ⟨.mutable, "self", .list t⟩
  match m, n with
  | "append", _ => some ⟨some self, [⟨.owned, "value", t⟩], .noneType, none, false⟩
  | "pop", 0 => some ⟨some self, [], t, none, true⟩
  | "pop", _ => some ⟨some self, [⟨.read, "i", .int⟩], t, none, true⟩
  | _, _ => none

/-- The name of the type `t`, as Mojo writes it without its parameters. -/
def typeName : Ty → Name
  | .int => "Int"
  | .bool => "Bool"
  | .str => "StringLiteral"
  | .noneType => "NoneType"
  | .unknown => "unknown"
  | .struct s => s
  | .list _ => "List"
  | .array .. => "Array"

/-- The method `fd` called as a function, its receiver first, or, when
it is `reflected`, with its first two parameters swapped
(`MojoGrimoire.Core.methodCallee`). -/
def asCallee (fd : FunDecl) (reflected : Bool) : FunDecl :=
  match reflected, fd.params with
  | true, a :: b :: ps => { fd with params := b :: a :: ps }
  | _, _ => fd

/-- The function that a call of `f` runs: the function `f`, or the
method that the callee `f` names (`MojoGrimoire.Core.methodCallee`). -/
def findCallee (prog : Program) (f : Name) : Option FunDecl :=
  match findFun prog f, calleeMethod f with
  | some fd, _ => some fd
  | none, some (s, m, reflected) =>
    ((findStruct prog s).bind (findMethod · m)).map (asCallee · reflected)
  | none, none => none

/-- Whether a call of `f` is a subscript `p[i]` that Mojo reads late: a
call of the `__getitem__` of a struct that also declares `__setitem__`,
whose subscript is a place of its own, read, as a place operand is, once
every operand of its operation is evaluated, when the getter is called.
With no `__setitem__`, the subscript is a value, and the getter is called
in order, as any other call is (#191). -/
def lateGetter (prog : Program) (f : Name) : Bool :=
  match calleeMethod f with
  | some (s, "__getitem__", false) =>
    (findStruct prog s).any fun sd => (findMethod sd "__setitem__").isSome
  | _ => false

/-- The signature of a call of `f`: the construction of the struct `f`,
which takes the parameters of its `__init__` after `self`, or each field
`var` when it is `@fieldwise_init`; otherwise the function `f`, or the
method that the callee `f` names, which takes its receiver as its first
argument. A struct wins over a function of the same name. `len` has none,
since it takes a list or an array of any type, or an `Int`. A method that the callee
names and its struct lacks is `missingMethod`: inference makes such a
call only of an in-place operator, `p += e`, whose struct lacks its
method (#191). -/
def callSig (prog : Program) (f : Name) : Except CheckError Signature :=
  match findStruct prog f, findCallee prog f with
  | some sd, _ => match sd.init with
    | some fd => pure ⟨none, fd.params.tail, .struct f, none, false⟩
    | none =>
      if sd.fieldwiseInit then
        pure ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct f, none, false⟩
      else throw (.noInitializer f)
  | none, some fd => pure (funSig fd false)
  | none, none => match calleeMethod f with
    | some (s, m, _) => throw (.missingMethod (.struct s) m)
    | none => throw (.unknownFunction f)

/-- Whether `print` can write a value of type `t`: an `Int`, a `Bool`, or a
list or an array of values it can write. -/
def printable : Ty → Bool
  | .int | .bool => true
  | .list t | .array t _ => printable t
  | _ => false

/-- How the values of the type `t` can be copied. `Int`, `Bool` and `None`
are implicitly copyable, as in Mojo; a list or an array only explicitly,
with `.copy()`, and only when its elements can be copied; string literals
are never copied. -/
def copyingOf (prog : Program) : Ty → Copying
  | .int | .bool | .noneType => .implicit
  | .struct s => (findStruct prog s).elim .none (·.copying)
  | .list t | .array t _ => if copyingOf prog t == .none then .none else .explicit
  | .str | .unknown => .none

/-- The signature of `copy`, the method that `p.copy()` calls on a value
of type `t`: it takes its receiver `read`, and nothing else. The parser
reads `p.copy()` as a copy, so a call of it as a method has arguments, too
many: the compiler reports that once it has typed them (#410). -/
def copySig (t : Ty) : Signature :=
  ⟨some ⟨.read, "self", t⟩, [], t, none, false⟩

/-- The signature of the method `m` on a value of type `t`, called with `n`
arguments: one of a list's methods, or a method of a struct, whose first
parameter takes the receiver. Every type that can be copied has `copy`
(`copySig`), a list and an array whatever their elements, and a struct
unless it declares a method or a field of that name; a struct that cannot
be copied has no `copy`, which the compiler reports as `notCopyable`
(#410). The other methods that a type lacks, and `copy` on `None`, are
unknown attributes, named with the type's name. -/
def methodSig (prog : Program) (t : Ty) (m : Name) (n : Nat) : Except CheckError Signature :=
  let noMethod : Except CheckError Signature :=
    if m == "copy" && t matches .list _ | .array .. | .int | .bool then pure (copySig t)
    else throw (.unknownAttribute (typeName t) m)
  match t with
  | .list u => (listMethod u m n).elim noMethod pure
  | .struct s => do
    let some sd := findStruct prog s | throw (.unknownStruct s)
    let some fd := findMethod sd m | do
      if m != "copy" || (fieldTy sd m).isSome then throw (.unknownAttribute s m)
      if copyingOf prog t == .none then throw (.notCopyable t)
      pure (copySig t)
    if fd.params.isEmpty then throw (.invalidSelf m)
    pure (funSig fd true)
  | _ => noMethod

/-- The names of the standard library's prelude that an assignment without
`var` may not take as its target, as the pinned compiler says,
"expression must be mutable in assignment" (#411): the names the model
knows, the functions `len`, `print` and `range`, the types `Int`, `Bool`,
`None`, `NoneType` and `Array`, and the traits that a struct may declare;
the functions `abs` and `min`, which #243 brings in, `max` and `pow`;
`StringLiteral` and `Writable`; and the types, traits and functions probed
for #436. A name of no declaration is the compiler's "implicit declaration",
which has no class. -/
def preludeNames : List Name :=
  ["len", "print", "range", "abs", "min", "max", "pow", "Int", "Bool", "None", "NoneType",
   "Array", "Copyable", "Movable", "ImplicitlyCopyable", "TrivialRegisterPassable",
   "StringLiteral", "Writable", "Dict", "Optional", "Float64", "UInt", "Tuple", "Span",
   "Error", "Some", "Equatable", "Hashable", "ord", "chr", "hash", "swap", "repr",
   "reversed", "enumerate", "zip", "input"]
/-- The prelude names that the compiler treats as builtin declarations while
resolving signatures. This is intentionally separate from `preludeNames`,
which also includes declarations whose assignment is immutable. -/
def resolutionPreludeNames : List Name :=
  ["len", "print", "range", "abs", "min", "max", "pow", "Int", "Bool", "None", "NoneType",
   "Array", "Copyable", "Movable", "ImplicitlyCopyable", "TrivialRegisterPassable",
   "StringLiteral", "Writable"]

/-- Whether the name `x` is one of the standard library's prelude
(`preludeNames`) that the program does not hide with a struct or a function
of its own: an assignment to a function of the program is #409's, and one
to a struct of the program, whatever its name, keeps `unknownVariable`,
where the compiler says `immutablePlace`. The checker also needs that no
variable in scope has that name. -/
def builtinName (prog : Program) (x : Name) : Bool :=
  preludeNames.contains x && (findStruct prog x).isNone && (findFun prog x).isNone

/-- Whether a call of `f` is one of the standard library's `range`: `f` is
`range`, and the program declares no struct and no function of that name
(#121). The checker also needs that no variable in scope has that name. -/
def builtinRange (prog : Program) (f : Name) : Bool :=
  f == "range" && builtinName prog f

/-- Whether the program declares no struct and no function named `print`,
so that a call of `print` on a line of its own is the `print` statement,
unless a variable in scope has that name. A struct or a function of that
name hides the standard library's `print`, as for `range` (#244). -/
def builtinPrint (prog : Program) : Bool :=
  builtinName prog "print"

/-- The parameters of the standard library's `range` called with `n`
arguments, each an `Int` taken `read`: `end`; `start` and `end`; or
`start`, `end` and `step`. With no argument it has one, and with more than
three it has three; the checker rejects a wrong number of arguments. -/
def rangeParams (n : Nat) : List Param :=
  (match n with
    | 0 | 1 => ["end"]
    | 2 => ["start", "end"]
    | _ => ["start", "end", "step"]).map (⟨.read, ·, .int⟩)

/-- The type of the field `f` of a value of type `t`. Only a struct has
fields; on any other type the field is an unknown attribute, named with
the type's name. -/
def fieldOf (prog : Program) (t : Ty) (f : Name) : Except CheckError Ty :=
  match t with
  | .struct s => do
    let some sd := findStruct prog s | throw (.unknownStruct s)
    let some ft := fieldTy sd f | throw (.unknownAttribute s f)
    pure ft
  | t => throw (.unknownAttribute (typeName t) f)

/-- The names of the fields of a value of type `t`: none unless `t` is a
struct. -/
def fieldNames (prog : Program) : Ty → List Name
  | .struct s => (findStruct prog s).elim [] (·.fields.map (·.1))
  | _ => []

/-- Whether a parameter or a field may be declared with the type `t`:
`Int`, `Bool`, a struct of the program, or a list or an array of such
values. -/
def validTy (prog : Program) : Ty → Bool
  | .int | .bool => true
  | .struct s => (findStruct prog s).isSome
  | .list t | .array t _ => validTy prog t
  | .str | .noneType | .unknown => false

/-- The type of what a value of type `t` holds through its lists and arrays:
the element type, through any number of them, or `t` itself. -/
def elemBase : Ty → Ty
  | .list t | .array t _ => elemBase t
  | t => t

/-- Whether a variable may be declared with the type `t`, which is also
the type of a literal's elements: as a parameter may (`validTy`), or
`None`, the type of a call that returns nothing, or a list or an array of
such values (#131). A type that inference cannot find is `unknown`, which
none may have. -/
def declarableTy (prog : Program) (t : Ty) : Bool :=
  elemBase t == .noneType || validTy prog t

/-- Whether a field of type `t` holds the struct it reaches through a list:
some list wraps it, under any number of arrays and lists. -/
def throughList : Ty → Bool
  | .list _ => true
  | .array t _ => throughList t
  | _ => false

/-- The structs that the fields of the struct `u` lead to, each the struct
of a field's element type, through the fields of a type `t` for which
`edge t` holds. -/
def successors (prog : Program) (edge : Ty → Bool) (u : Name) : List Name :=
  (findStruct prog u).elim [] fun sd => sd.fields.filterMap fun (_, t) =>
    match elemBase t with
    | .struct v => if edge t then some v else none
    | _ => none

/-- The structs reached from `seen` through the fields for which `edge`
holds, in at most `fuel` more steps: each step adds the successors of
`frontier`, the structs that the last step added, not seen yet. The search
ends when a step adds nothing. It gives `none` when the fuel runs out
first, so that a caller cannot mistake a search cut short for a complete
one. -/
def reach (prog : Program) (edge : Ty → Bool) : Nat → List Name → List Name → Option (List Name)
  | _, seen, [] => some seen
  | 0, _, _ => none
  | fuel + 1, seen, frontier =>
    let next := (frontier.flatMap (successors prog edge)).eraseDups.filter (!seen.contains ·)
    reach prog edge fuel (seen ++ next) next

/-- Whether the struct `s` lies on a cycle of fields that the fixed compiler
rejects, through a field of type `t`. A field leads to the struct of its
element type, and through a list when some list wraps it. A cycle with no
field through a list is rejected: a struct that holds itself directly, or
through arrays, has no finite layout. A cycle with a field through a list
is accepted, whatever its other fields, since the list keeps it finite;
the compiler rejects some of these, a compiler bug (D-0006). So the field
is rejected when it leads back to `s` along fields none of which is
through a list. Every cycle of direct fields is one of them, which keeps
finite each walk over the direct fields of structs, such as the blank of
a struct in the interpreter.

Each step of the search adds a struct of the program not seen yet, except
perhaps the last, which can add only names that the program does not
declare, which lead nowhere. So as many steps as the program has structs,
and one more, end it. A search that runs out of fuel rejects the field: it
never accepts a field it has not finished searching. -/
def rejectedCycle (prog : Program) (s : Name) (t : Ty) : Bool :=
  match elemBase t with
  | .struct v =>
    !throughList t &&
      (reach prog (!throughList ·) (prog.structs.length + 1) [v] [v]).all (·.contains s)
  | _ => false

/-- Whether a place passed to the parameter `prm` is passed by value: to a
`var` parameter, or a value used by value (`byValueIn`) to a `read` one,
which Mojo copies. Any other place is passed by reference. -/
def passedByValue (prog : Program) (prm : Param) : Bool :=
  prm.conv == .owned || (prm.conv == .read && byValueIn prog prm.ty)

/-- The place that a method call consumes when its receiver `p` is `q^`
and its `self` has the convention `c`: `q`, when `self` is `var`. Any other
receiver is passed as its convention says. -/
def consumedReceiver (c : Conv) : Place → Option Place
  | .transferred q => if c == .owned then some q else none
  | _ => none

end MojoGrimoire.Check
