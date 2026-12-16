import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Check.MethodSignature

/-!
What the checker looks up in a program: its structs and functions, the
fields and methods of a struct, the signature of each call and method call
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

/-- The function named `f`, if the program declares one. -/
def findFun (prog : Program) (f : Name) : Option FunDecl :=
  prog.funs.find? (·.name == f)

/-- The type of the field `f` of the struct `sd`, if it has one. -/
def fieldTy (sd : StructDecl) (f : Name) : Option Ty :=
  (sd.fields.find? (·.1 == f)).map (·.2)

/-- The method named `m` of the struct `sd`, if it has one. -/
def findMethod (sd : StructDecl) (m : Name) : Option FunDecl :=
  sd.methods.find? (·.name == m)

/-- The members that the struct `sd` has without declaring them: those that
every struct has, and those that its traits give. -/
def implicitMembers (sd : StructDecl) : List Name :=
  ["__init__", "__deinit__", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"] ++
  (if sd.copying != .none then ["copy", "__unsafe_is_trivially_copyable"] else []) ++
  sd.conformances.flatMap fun
    | "Equatable" => ["__eq__", "__ne__"]
    | "Comparable" => ["__eq__", "__ne__", "__le__", "__gt__", "__ge__"]
    | "KeyElement" => ["__eq__", "__ne__", "__hash__"]
    | "Hashable" => ["__hash__"]
    | "Identifiable" => ["__isnot__"]
    | "Writable" => ["write_to", "write_repr_to"]
    | "Writer" => ["write"]
    | _ => []

/-- Whether the struct `sd` has a member named `m`: a field, a method, under
any of its overloads' names, or an implicit member. `__del__`, the
destructor's older name, is never one, declared or not (#1037). -/
def hasMember (sd : StructDecl) (m : Name) : Bool :=
  (fieldTy sd m).isSome || (m != "__del__" && sd.methods.any (baseName ·.name == m)) ||
    (implicitMembers sd).contains m

/-- The error of the member `m`, used on the name of the struct `s`, which
lacks it: `notCopyable` for `copy`, and otherwise `unknownAttribute`. -/
def lackedMember (s m : Name) : CheckError :=
  if m == "copy" then .notCopyable (.struct s) else .unknownAttribute s m

/-- The error of a call of `m` on the name of the struct `s`, which declares
no such method: `unknownVariable` for a field, whose use without an instance
the compiler reports without a class here, `lackedMember` for a member that
`s` lacks, and `unknownAttribute` for an implicit one. -/
def memberCallError (prog : Program) (s m : Name) : CheckError :=
  match findStruct prog s with
  | some sd =>
    if (fieldTy sd m).isSome then .unknownVariable s
    else if hasMember sd m then .unknownAttribute s m
    else lackedMember s m
  | none => .unknownAttribute s m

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

/-- The name of the type `t`, as Mojo writes it without its parameters. -/
def typeName : Ty → Name
  | .int => "Int"
  | .bool => "Bool"
  | .str => "StringLiteral"
  | .noneType => "NoneType"
  | .unknown => "unknown"
  | .struct s => (rangeType? (.struct s)).elim s (·.baseName)
  | .list _ => "List"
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

/-- An operator lowered to a function call is still a method call when
no overload fits. Distinguish that case from the static call `S.m(...)`,
whose overload resolution reports a function error. -/
def operatorNoMatch (m : Name) : Name := "$operator" ++ noMatchName m

/-- The method named in a failed operator lookup. -/
def failedOperator (f : Name) : Option Name := do
  let (_, m, _) ← calleeMethod f
  guard (m.startsWith "$operator" && isNoMatchName m)
  return markedBaseName (m.drop "$operator".length).toString

/-- The signature of a call of `f`: the construction of the struct `f`,
which takes the parameters of its `__init__` after `self`, or each field
`var` when the fieldwise initializer is selected. Both give the declared
struct type, including a call by an internal overload name. Other calls
select the function `f` or the method it names, with its receiver as its first
argument. A struct wins over a function of the same name. An undeclared
function is `unknownVariable` (#126). The built-in `len`, `print`,
`range`, `iter` and `next` have no declared signature either, and
`checkExprAs` handles them separately.
A method that the callee
names and its struct does not declare is `missingMethod` for `p += e`'s
in-place method (#191), and otherwise `memberCallError` (#387, #1037). A call of an
overloaded name that no declaration fits is `noMatchingInit` for a
function or a static call, `noMatchingMethod` for an operator. A call
that two fit equally well is `ambiguousCall` of the function's or the
method's name (#417, #761). -/
def callSig (prog : Program) (f : Name) : Except CheckError Signature :=
  match findStruct prog f, findCallee prog f with
  | some sd, _ => match sd.init with
    | some fd => pure ⟨none, fd.params.tail, .struct f, none, false⟩
    | none =>
      if sd.fieldwiseInit then
        pure ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct sd.name, none, false⟩
      else throw (.noInitializer f)
  | none, some fd => pure (funSig fd false)
  | none, none => if let some m := failedOperator f then throw (.noMatchingMethod m) else
    if isNoMatchName f then
      match calleeMethod (markedBaseName f) with
      | some (s, "__init__", _) => throw (.noMatchingInit (.struct s))
      | _ => throw (.noMatchingInit .unknown)
    else
    if isAmbiguousName f then
      let g := markedBaseName f
      throw (.ambiguousCall ((calleeMethod g).elim g (·.2.1))) else
    match calleeMethod f with
    | some (s, m, _) =>
      throw (if inPlaceCallee f then .missingMethod (.struct s) m
        else memberCallError prog s m)
    | none => throw (.unknownVariable f)

/-- The result known from a callee's declaration, including the built-in
`len` when nothing hides it. The form of a range depends on its bounds
and is chosen separately. -/
def declaredResult (prog : Program) (f : Name) : Option Ty :=
  match callSig prog f with
  | .ok sig => some sig.result
  | .error _ => if f == "len" then some .int else none

/-- How the values of the type `t` can be copied. `Int`, `Bool`, `None`
and functions are implicitly copyable, as in Mojo; a list or an array only
explicitly, with `.copy()`, and only when its elements can be copied;
string literals are never copied. -/
def copyingOf (prog : Program) : Ty → Copying
  | .int | .bool | .noneType | .fn .. => .implicit
  | .listIter _ k => if k == .consuming then .none else .implicit
  | .struct s => (dataStruct prog s).elim (if Ty.struct s == errorTy prog then .implicit else .none) (·.copying)
  | .list t | .array t _ => if copyingOf prog t == .none then .none else .explicit
  | .str | .unknown => .none

/-- The internal name of reflection on the fields of an Equatable struct.
It cannot be written in source. -/
def fieldEquality : Name := "$fieldEquality"

/-- Whether the type `t` implements Equatable. Comparable inherits
Equatable. A method named `__eq__` alone does not declare either trait. -/
def equatable (prog : Program) : Ty → Bool
  | .int | .bool => true
  | .list u | .array u _ => equatable prog u
  | .struct s => (findStruct prog s).any fun sd =>
    sd.conformances.contains "Equatable" || sd.conformances.contains "Comparable"
  | _ => false

/-- Element comparisons required by a search, after matching arguments. -/
def searchMisfit (prog : Program) (t : Ty) (m : Name) : Bool :=
  match t with
  | .list u => if m == "__reversed__" then copyingOf prog u == .none else
      (listMethodName m == "index" || m == "count" || m == "__contains__") && !equatable prog u
  | .array u _ => m == "__contains__" && !equatable prog u
  | _ => false

/-- The signature of the method `m` on a value of type `t`, called with `n`
arguments: one of a list's or an array's methods, or a method of a
struct, whose first input takes the receiver. Copyable data types have `copy`
(`copySig`), a list and an array whatever their elements, and a struct
unless it declares a method or a field of that name; a struct that cannot
be copied has no `copy`, which the compiler reports as `notCopyable`
(#410). On a list whose elements cannot be copied, `resize` with a
fill value, `extend` from a span and a strided slice give `noMatchingMethod`. All require
`Copyable` (#910, #907, #1225). The other methods that a type lacks, and `copy` on
`None` or a function, are unknown attributes, named with the type's name. A call of an
overloaded method that no declaration fits is `noMatchingMethod`, and one
that two fit equally well `ambiguousCall` (#417, #761). -/
def methodSig (prog : Program) (t : Ty) (m : Name) (n : Nat) : Except CheckError Signature :=
  let noMethod : Except CheckError Signature :=
    if m == "copy" && t matches .list _ | .array .. | .int | .bool then pure (copySig t)
    else throw (.unknownAttribute (typeName t) m)
  match t with
  | .listIter u k => match iteratorMethod u k m with
    | some sig => pure sig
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
    let some sd := dataStruct prog s | throw (.unknownStruct s)
    let some fd := findMethod sd m | do
      if m == fieldEquality && equatable prog t then return seqMethodSig t
      if isNoMatchName m then throw (.noMatchingMethod (markedBaseName m))
      if isAmbiguousName m then throw (.ambiguousCall (markedBaseName m))
      if m != "copy" || (fieldTy sd m).isSome then throw (.unknownAttribute (typeName t) m)
      if copyingOf prog t == .none then throw (.notCopyable t)
      pure (copySig t)
    if fd.params.isEmpty then throw (.invalidSelf m)
    pure (funSig fd true)
  | _ => noMethod

/-- Whether the name `x` is one of the standard library's prelude
(`preludeNames`) that the program does not hide with a struct or a function
of its own. Such a struct or function is the declaration that the name
finds instead, and `declarationTarget` (`MojoGrimoire.Check.Target`)
reports an assignment to it as `immutablePlace` too (#431). The checker
also needs that no variable in scope has that name. -/
def builtinName (prog : Program) (x : Name) : Bool :=
  preludeNames.contains x && (findStruct prog x).isNone && (findFun prog x).isNone

/-- Whether a call of `f` is one of the standard library's `range`: `f` is
`range`, and the program declares no struct and no function of that name
(#121). The checker also needs that no variable in scope has that name. -/
def builtinRange (prog : Program) (f : Name) : Bool :=
  f == "range" && builtinName prog f

/-- A standard iterator function that the program does not declare.
As with `range`, a local binding can still hide it. -/
def builtinIteration (prog : Program) (f : Name) : Bool :=
  (f == "iter" || f == "next") && builtinName prog f

/-- The result of a standard iterator function applied to a range.
`iter` keeps its type. `next` gives one element. -/
def iterationResult (f : Name) (t : Ty) : Option Ty := do
  let r ← rangeType? t
  let method := if f == "next" then "__next__" else "__iter__"
  return (← rangeMethod r method 0).result

/-- A scalar or `None` is never an iterator. Other iterables have
their own rules, such as a list's (#1214). -/
def iterationMisfit : Ty → Bool
  | .int | .bool | .noneType => true
  | _ => false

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
    let some sd := dataStruct prog s | throw (.unknownStruct s)
    let some ft := fieldTy sd f | throw (.unknownAttribute (typeName t) f)
    pure ft
  | t => throw (.unknownAttribute (typeName t) f)

/-- The names of the fields of a value of type `t`: none unless `t` is a
struct. -/
def fieldNames (prog : Program) : Ty → List Name
  | .struct s => (dataStruct prog s).elim [] (·.fields.map (·.1))
  | _ => []

mutual
/-- Whether a parameter or a field may be declared with the type `t`:
`Int`, `Bool`, a struct of the program, a list or an array of such values,
or a function type with unnamed parameters before distinct named ones,
whose parameter types are such types and whose result is
one or `None` (#418). -/
def validTy (prog : Program) : Ty → Bool
  | .int | .bool => true
  | .struct s => Ty.struct s == errorTy prog || (dataStruct prog s).isSome
  | .list t | .listIter t _ | .array t _ => validTy prog t
  | .fn ps r _ =>
    !badOrderInParams false ps && (repeatedParam [] ps).isNone &&
      validParams prog ps && (r == .noneType || validTy prog r)
  | .str | .noneType | .unknown => false

/-- Whether each parameter of a function type has a type that a parameter
may be declared with (`validTy`). -/
def validParams (prog : Program) : FnParams → Bool
  | .nil => true
  | .cons _ _ t ps => validTy prog t && validParams prog ps
end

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
