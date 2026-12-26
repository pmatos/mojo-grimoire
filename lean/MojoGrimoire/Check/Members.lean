import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Core.Tuple

/-!
The functions of a program, and the members of its structs: the type of a
field, the method of a name, the members that a struct has without
declaring them, and the errors of a member that it lacks.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The declaration `fd` as a call sees it whose arguments have the turns
`turns`: its parameters in the order of the arguments, and its result last
(#1740). -/
def turnedDecl (turns : List Nat) (fd : FunDecl) : FunDecl :=
  if turns.isEmpty then fd else
    let (outs, ps) := fd.params.partition (·.conv == .out)
    { fd with params := inText turns ps ++ outs }

/-- The function named `f`, if the program declares one, as a call of `f`
sees it when its arguments have turns (`turnedDecl`). -/
def findFun (prog : Program) (f : Name) : Option FunDecl :=
  prog.funs.find? (·.name == f) <|>
    if !f.startsWith "#" then none else
      let (ts, g) := calleeTurns f
      (prog.funs.find? (·.name == g)).map (turnedDecl ts)

/-- The type of `t[K]`, the field `f` of the tuple type `sd`, when it has no
element `K`: the type of its elements when they share one, and otherwise
no known type, which has no operation. Instantiation rejects the index
(`MojoGrimoire.Check.checkTupleIndex`). -/
def outsideElementTy (sd : StructDecl) (f : Name) : Option Ty := do
  guard (isTupleName sd.name && (tupleIndex? f).isSome)
  match (sd.fields.map (·.2)).eraseDups with
  | [t] => some t
  | _ => some .unknown

/-- The type of the field `f` of the struct `sd`, if it has one: for a tuple
type, whose fields are its elements, also that of an index past them
(`outsideElementTy`). -/
def fieldTy (sd : StructDecl) (f : Name) : Option Ty :=
  (sd.fields.find? (·.1 == f)).map (·.2) <|> outsideElementTy sd f

/-- The method named `m` of the struct `sd`, if it has one. -/
def findMethod (sd : StructDecl) (m : Name) : Option FunDecl :=
  sd.methods.find? (·.name == m)

/-- Whether the operation at the top of `e` is a call that is declared to
raise, where `tyOf` gives the type of a place. The place that it is assigned
to takes the result once it is there. -/
def raisesAtTop (prog : Program) (tyOf : Place → Option Ty) : Expr → Bool
  | .withDrops e .. => raisesAtTop prog tyOf e
  | .call f _ => match findFun prog f with
    | some fd => fd.raises
    | none => (calleeStruct prog f).any (·.init.any (·.raises))
  | .callValue t@(.fn ..) _ _ => t.callRaises
  | .method p m _ => match tyOf p with
    | some (.struct s) => ((findStruct prog s).bind (findMethod · m)).any (·.raises)
    | _ => false
  | _ => false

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

/-- The error of `x.copy()` on a value of the type `t`, which cannot be
copied: a tuple or an optional value has the method, but with the
constraint that what it holds can be copied (#1332). A hasher has none, nor has an
iterator that owns the elements of a list (#1825). -/
def uncopyable (t : Ty) : CheckError :=
  if t == .struct hasherName then .notCopyable t else
  match t with
  | .struct s => if isAppliedName (heldStruct s) && !ownsMemory s && genericOf? s != some "_OwnedIter" && genericOf? s != some "Atomic" then .violatedConstraint t "Copyable" else .notCopyable t
  | _ => .notCopyable t

/-- The error of the member `m`, used on the name of the struct `s`, which
lacks it: `uncopyable` for `copy`, and otherwise `unknownAttribute`. -/
def lackedMember (s m : Name) : CheckError :=
  if m == "copy" then uncopyable (.struct s) else .unknownAttribute s m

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


/-- Whether the initializer `fd` of the struct `sd`, which is
`@fieldwise_init`, repeats the initializer that the compiler synthesizes,
which the compiler rejects: "'S' has an explicitly declared fieldwise
initializer" (#449). It takes `out self`, then one parameter per field, of
the field's type, in the order of the fields, whatever their names, and
returns nothing, and each of those parameters is `imm` or `var`, in any mix.
Any other initializer is an overload of the synthesized one, one with
`mut` parameters too, on which the pin crashes when every field is an
`Int`, a `Bool` or `None` (D-0016). -/
def repeatsFieldwise (sd : StructDecl) (fd : FunDecl) : Bool :=
  match fd.params with
  | ⟨.out, "self", .struct s⟩ :: ps =>
    s == sd.name && fd.result == .noneType && ps.map (·.ty) == sd.fields.map (·.2) &&
      ps.all fun p => p.conv == .read || p.conv == .owned
  | _ => false

/-- Whether the struct `sd` is `@fieldwise_init` and one of its
initializers repeats the synthesized one (`repeatsFieldwise`). The one of an
`enum` or a `union` takes hidden fields, which none repeats (#1810). -/
def repeatedFieldwise (sd : StructDecl) : Bool :=
  sd.fieldwiseInit && !sd.fields.any (·.1 == tagField) && (sd.replacedInits ++ sd.init.toList).any (repeatsFieldwise sd)

/-- An operator lowered to a function call is still a method call when
no overload fits. Distinguish that case from the static call `S.m(...)`,
whose overload resolution reports a function error. -/
def operatorNoMatch (m : Name) : Name := "$operator" ++ noMatchName m

/-- The method named in a failed operator lookup. -/
def failedOperator (f : Name) : Option Name := do
  let (_, m, _) ← calleeMethod f
  guard (m.startsWith "$operator" && isNoMatchName m)
  return markedBaseName (m.drop "$operator".length).toString

end MojoGrimoire.Check
