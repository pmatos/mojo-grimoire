import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Check.BoundMembers

/-!
The members of the standard library's types that the pinned compiler has
and the model does not (#911, #977, #1331). A use of one is outside the
subset, where a name that the type lacks stays an unknown attribute.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core
open MojoGrimoire.Check (findStruct triviallyFlags memberKind?)

/-- The members of the standard library's `List` that the pinned compiler
has and whose types the model does not have yet (#911). -/
def unmodelledListMembers : List Name :=
  ["unsafe_take_allocation", "_storage", "_storage_ptr", "_unsafe_next_uninit_ptr", "_dangling_storage",
   "_dealloc_storage", "_write_self_to", "_PointerType", "_InteriorOrigin"]

/-- The members of a view of elements that the pinned compiler has and the model does not (#1225): the
functions that work on vectors of elements, and what no program needs. -/
def unmodelledViewMembers : List Name :=
  ["__merge_with__", "_is_convertible_to_device_type", "_is_implicitly_encodable_to", "_to_device_type",
   "_unchecked_get", "_write_self_to", "apply", "as_ref", "classify_niche", "count", "get_type_name", "niche_count",
   "unsafe_origin_cast", "write_niche", "_data", "_len"]

/-- The methods of a number that the pinned compiler has and the model does
not (#1331), or only for some arguments: the operators called by name
(`TyEnv.namedMember`), the conversions, the roundings, and those that a SIMD
vector has for its lanes. The members that are
constants are compile-time ones (`compileTimeMember`), and a call of
`__init__` is left to the checker (#1029). -/
def unmodelledNumberMembers : List Name :=
  ["__deinit__", "__len__", "__bool__", "__int__", "__float__", "__hash__",
   "__ceil__", "__floor__", "__trunc__", "__round__", "__abs__", "__divmod__", "__contains__",
   "__getitem__", "__setitem__", "__pow__", "__ipow__", "__neg__", "__pos__", "__invert__",
   "__add__", "__radd__", "__iadd__", "__sub__", "__rsub__", "__isub__",
   "__mul__", "__rmul__", "__imul__", "__floordiv__", "__rfloordiv__", "__ifloordiv__",
   "__truediv__", "__rtruediv__", "__itruediv__", "__mod__", "__rmod__", "__imod__", "__rpow__",
   "__and__", "__rand__", "__iand__", "__or__", "__ror__", "__ior__",
   "__xor__", "__rxor__", "__ixor__", "__lshift__", "__rlshift__", "__ilshift__",
   "__rshift__", "__rrshift__", "__irshift__",
   "__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__", "eq", "ne", "lt", "le", "gt", "ge",
   "clamp", "fma", "shuffle", "slice", "join", "select", "insert", "split", "value", "cast",
   "reduce", "reduce_max", "reduce_min", "reduce_add", "reduce_mul", "reduce_and", "reduce_or",
   "reduce_bit_count", "is_power_of_two", "from_bytes", "as_bytes", "to_bits",
   "interleave", "deinterleave", "rotate_left", "rotate_right", "shift_left", "shift_right",
   "write_to", "write_repr_to", "_mlir_value", "_refine"]

/-- The construct outside the subset that a use of the member `m` of a
number is. -/
def outsideNumberMember (m : Name) : String := s!"the member `{m}` of a number"

/-- The exclusion of the member `m` of a vector whose type is the struct `s`,
when it is one that inference did not find an operation for, and that the struct
does not declare (`vectorDecl`, #1813). -/
def vectorMemberOutside (s m : Name) : Option String :=
  let declared := ["__getitem__", "__setitem__", "__len__", "__bool__", "__eq__", "__ne__", "__contains__", "write_to"]
  if isVectorName s && (unmodelledNumberMembers.contains m && !declared.contains m || m == "dtype") then
    some s!"the member `{m}` of a vector" else none

/-- The exclusion of a conversion `T(…)` to a number type of several values,
which gives a SIMD vector's lanes, or names them (#1331), and of an operation on
vectors with a result that the model does not have (#1813), and of a member
whose type only the place it stands in tells. -/
def numberCallOutside (prog : Program) (f : Name) (args : List Expr) : Option String :=
  if f == vectorOutside then some "a vector with values missing, or an operation with arguments not written out" else
  if f == expectedMember && !prog.structs.any (·.name == "DType") then some "a member of the type that is expected" else
  if args.length > 1 && (numberCallee? prog f).isSome then
    some "a number made of several values" else none

/-- The public compile-time members of a value of type `t` (#977).
`MojoGrimoire.Check.memberKind?` tells those of the library's types. An ordinary
struct has the move and destruction flags, but the copy flag requires
copying. An explicit field or method of the struct keeps its meaning. -/
def compileTimeMember (prog : Program) (t : Ty) (m : Name) : Bool :=
  let copy := m == "__unsafe_is_trivially_copyable"
  let flag := triviallyFlags.contains m
  memberKind? prog t m matches some .constant | some .type || match t with
  | .string => flag
  | .struct s =>
    if let some r := rangeType? t then
      flag || ["Element", "IteratorType", "ReversedType", "dtype"].contains m ||
        (r.form == .strided && m == "forward")
    else flag && (findStruct prog s).any fun sd =>
      (!copy || sd.copying != .none) && (MojoGrimoire.Check.fieldTy sd m).isNone &&
        (MojoGrimoire.Check.findMethod sd m).isNone
  | _ => false

/-- What the call `f` is when it gives views that the model does not follow: an
operator on a list of them, or a generic function whose result has the type of one
of its type parameters, where `views` says whether an argument is a view. -/
def viewCallOutside (prog : Program) (f : Name) (views : Thunk Bool) : Option String :=
  if (libraryFunction? f).any fun (g, u) => g.startsWith "list" && u == Print.tyText textSpan then
    some "an operator on a list of views"
  else if (MojoGrimoire.Check.decodeInstance f).any (fun (g, _) => ((prog.generics.lookup g).getD []).any fun (x, _) =>
    prog.funs.any fun fd => fd.name == g && fd.result == .struct x) && views.get then some "a generic function that gives a view"
  else none

end MojoGrimoire.Parse
