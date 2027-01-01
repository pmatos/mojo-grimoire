import MojoGrimoire.Core.Types

/-!
The members of the types of the standard library, and what each is (#1036,
#935). The lists come from the language server of the pinned compiler, which
names the members of a type, and from about 50,000 identifiers of the library
and of the programs here, each probed as `_ = T.m`. What a member is follows
from what the compiler says of each use of it: `_ = x.m`, `print(x.m)`,
`x.m = 1`, `x.m += 1`, `_ = x.m^` and `ref r = x.m`
(`tests/sweep/prelude-members/README.md`). `Members.kind?` looks one up, and
`MojoGrimoire.Check.memberKind?` finds the lists of a type.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a member of a type of the library is. A `constrained` method exists only
for some parameters of the type, and not for those of this one. -/
inductive MemberKind where
  | field
  | constant
  | type
  | method
  | overloaded
  | constrained
  deriving DecidableEq, Repr

/-- The members of a type by what they are. -/
structure Members where
  /-- The methods that the type declares once. -/
  methods : List Name
  /-- The methods that it declares several times. -/
  overloaded : List Name := []
  /-- The methods that exist only for other parameters of the type. -/
  constrained : List Name := []
  /-- The values that the type alone gives. -/
  constants : List Name := []
  /-- The types that it names, and values that nothing can print. -/
  types : List Name := []
  /-- The parts of a value of the type. -/
  fields : List Name := []

/-- What the member `m` is, if there is one. -/
def Members.kind? (ms : Members) (m : Name) : Option MemberKind :=
  if ms.methods.contains m then some .method
  else if ms.overloaded.contains m then some .overloaded
  else if ms.constrained.contains m then some .constrained
  else if ms.constants.contains m then some .constant
  else if ms.types.contains m then some .type
  else if ms.fields.contains m then some .field
  else none

/-- The members of a number. -/
def numberMembers : Members where
  methods :=
    ["__abs__", "__add__", "__and__", "__bool__", "__ceil__", "__ceildiv__", "__contains__", "__deinit__",
     "__divmod__", "__eq__", "__float__", "__floor__", "__floordiv__", "__ge__", "__getitem__", "__gt__",
     "__hash__", "__iadd__", "__iand__", "__ifloordiv__", "__ilshift__", "__imod__", "__imul__", "__int__",
     "__invert__", "__ior__", "__ipow__", "__irshift__", "__isub__", "__itruediv__", "__ixor__", "__le__",
     "__len__", "__lshift__", "__lt__", "__mlir_index__", "__mod__", "__mul__", "__ne__", "__neg__", "__or__", "__pos__",
     "__pow__", "__radd__", "__rand__", "__rfloordiv__", "__rlshift__", "__rmod__", "__rmul__", "__ror__",
     "__rpow__", "__rrshift__", "__rshift__", "__rsub__", "__rtruediv__", "__rxor__", "__setitem__", "__sub__",
     "__truediv__", "__trunc__", "__xor__", "_dynamic_shuffle", "_is_convertible_to_device_type",
     "_is_implicitly_encodable_to", "_refine", "_shuffle_list", "_shuffle_variadic", "_to_bits_signed",
     "_to_device_type", "as_bytes", "cast", "clamp", "copy", "deinterleave", "eq", "fma", "from_bytes",
     "from_endian", "ge", "get_type_name", "gt", "insert", "interleave", "join", "le", "lt", "ne", "product",
     "reduce_add", "reduce_and", "reduce_bit_count", "reduce_max", "reduce_min", "reduce_mul", "reduce_or",
     "reversed", "rotate_left", "rotate_right", "select", "shift_left", "shift_right", "slice", "split", "sum",
     "to_bits", "to_endian", "to_python_object", "tuple", "value", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__", "__round__", "reduce", "shuffle"]
  constrained :=
    ["_decimal_digit_count", "is_power_of_two", "try_cast", "write_padded"]
  constants :=
    ["DTYPE", "MAX", "MAX_FINITE", "MIN", "MIN_FINITE", "__unsafe_is_trivially_copyable",
     "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable", "_storage_bit_width", "dtype",
     "is_static_value", "is_tuple", "is_value", "max", "max_finite", "min", "min_finite", "static_value"]
  types :=
    ["ConversionToPythonErrorType", "ParamListType", "_Mask", "_ParamListType", "_T", "_mlir_type",
     "_to_int_vector", "device_type", "length"]
  fields :=
    ["_mlir_value"]

/-- The members of a `Bool`. -/
def boolMembers : Members where
  methods :=
    ["__and__", "__bool__", "__deinit__", "__eq__", "__float__", "__ge__", "__gt__", "__hash__", "__iand__",
     "__int__", "__invert__", "__ior__", "__ixor__", "__le__", "__lt__", "__ne__", "__or__", "__rand__",
     "__ror__", "__rxor__", "__xor__", "_get_enum_discriminant", "_unsafe_get_enum_payload", "copy",
     "to_python_object", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__"]
  constants :=
    ["MAX", "MIN", "__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable",
     "__unsafe_is_trivially_movable", "_enum_has_no_payloads", "_enum_is_exhaustive", "max", "min"]
  types :=
    ["ConversionToPythonErrorType", "_EnumEltTypeForCase", "_enum_case_names", "_enum_case_types",
     "_is_empty_payload"]
  fields :=
    ["_mlir_value"]

/-- The members of a `DType`. -/
def dtypeMembers : Members where
  methods :=
    ["__deinit__", "__eq__", "__hash__", "__ne__", "_as_ui8", "_from_str", "_from_ui8",
     "_is_non_index_integral", "copy", "exponent_bias", "exponent_width", "get_value", "is_float8",
     "is_floating_point", "is_half_float", "is_integral", "is_numeric", "is_signed", "is_unsigned",
     "mantissa_width", "max_exponent", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__", "_match"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable",
     "_uint1", "_uint2", "_uint4", "bfloat16", "bool", "float16", "float32", "float4_e2m1fn", "float64",
     "float6_e2m3fn", "float6_e3m2fn", "float8_e3m4", "float8_e4m3fn", "float8_e4m3fnuz", "float8_e5m2",
     "float8_e5m2fnuz", "float8_e8m0fnu", "int", "int128", "int16", "int256", "int32", "int64", "int8", "uint",
     "uint128", "uint16", "uint256", "uint32", "uint64", "uint8"]
  types :=
    ["_mlir_type"]
  fields :=
    ["_mlir_value"]

/-- The members of an `Error`. -/
def errorMembers : Members where
  methods :=
    ["__deinit__", "copy", "get_stack_trace", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"]
  fields :=
    ["_error", "_stack_trace"]

/-- The members of a `Codepoint`. -/
def codepointMembers : Members where
  methods :=
    ["__deinit__", "__eq__", "__ge__", "__gt__", "__int__", "__le__", "__lt__", "__ne__", "_is_ascii_printable",
     "copy", "from_u32", "is_ascii", "is_ascii_digit", "is_ascii_lower", "is_ascii_printable", "is_ascii_upper",
     "is_posix_space", "is_python_space", "to_u32", "unsafe_decode_utf8_codepoint", "unsafe_write_utf8",
     "utf8_byte_length", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__", "ord"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"]
  fields :=
    ["_scalar_value"]

/-- The members of a list. -/
def listMembers : Members where
  methods :=
    ["__add__", "__bool__", "__contains__", "__deinit__", "__eq__", "__getitem__", "__hash__", "__iadd__",
     "__imul__", "__iter__", "__len__", "__mul__", "__ne__", "__reversed__", "_annotate_delete",
     "_annotate_increase", "_annotate_new", "_annotate_shrink", "_dangling_storage", "_dealloc_storage",
     "_grow_amortized", "_niched_field", "_realloc", "_storage_ptr", "_unchecked_grow",
     "_unsafe_assume_destroyed_and_deallocate", "_unsafe_next_uninit_ptr", "_write_self_to", "append",
     "byte_length", "capacity", "classify_niche", "clear", "copy", "count", "deinit_with", "extend", "index",
     "insert", "niche_count", "reserve", "reverse", "shrink", "swap_elements", "try_index", "unsafe_get",
     "unsafe_ptr", "unsafe_set", "unsafe_take_allocation", "write_niche", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__", "pop", "resize"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable",
     "_InteriorOrigin", "_kgen_niched_field_name"]
  types :=
    ["IteratorOwnedType", "IteratorType", "T", "_NichedField", "_PointerType"]
  fields :=
    ["_len", "_storage"]

/-- The members of an array. -/
def arrayMembers : Members where
  methods :=
    ["__contains__", "__deinit__", "__eq__", "__ge__", "__getitem__", "__getitem_param__", "__gt__", "__hash__",
     "__iter__", "__le__", "__len__", "__lt__", "__ne__", "__reversed__", "_byte_size_favors_field_copy",
     "_compare", "_is_convertible_to_device_type", "_is_implicitly_encodable_to", "_to_device_type",
     "_unchecked_get", "_write_self_to", "concat", "copy", "deinit_with", "get_type_name", "ptr", "repeat",
     "uninitialized", "unsafe_get", "unsafe_ptr", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__"]
  constrained :=
    ["unsafe_assume_init"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable",
     "_cabi_length", "length"]
  types :=
    ["IteratorOwnedType", "IteratorType", "T", "_DeviceElementType", "_cabi_element_type", "device_type",
     "type"]
  fields :=
    ["_array"]

/-- The members of a view of the elements of a list or an array. -/
def viewMembers : Members where
  methods :=
    ["__bool__", "__contains__", "__deinit__", "__eq__", "__hash__", "__iter__", "__len__", "__merge_with__",
     "__ne__", "__reversed__", "_is_convertible_to_device_type", "_is_implicitly_encodable_to",
     "_to_device_type", "_unchecked_get", "_write_self_to", "apply", "as_imm", "as_ref", "binary_search_by",
     "classify_niche", "copy", "copy_from", "count", "fill", "get_type_name", "niche_count", "reverse",
     "swap_elements", "unsafe_get", "unsafe_origin_cast", "unsafe_ptr", "unsafe_subspan",
     "unsafe_swap_elements", "write_niche", "write_repr_to", "write_to"]
  overloaded :=
    ["__getitem__", "__init__"]
  constrained :=
    ["unsafe_assume_init"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable",
     "mut"]
  types :=
    ["Immutable", "IteratorOwnedType", "IteratorType", "T", "_PointerType", "device_type", "origin"]
  fields :=
    ["_data", "_len"]

/-- The members of an optional value. -/
def optionalMembers : Members where
  methods :=
    ["__bool__", "__deinit__", "__getitem__", "__hash__", "__invert__", "__is__", "__isnot__", "__iter__",
     "_get_enum_discriminant", "_is_convertible_to_device_type", "_is_implicitly_encodable_to",
     "_to_device_type", "_unsafe_element_ptr", "_unsafe_get_enum_payload", "_unsafe_take_element",
     "_unsafe_unchecked_value", "_write_to", "and_then", "bounds", "copy", "deinit_assert_empty", "deinit_with",
     "get_type_name", "map", "or_else", "take", "unsafe_take", "unsafe_value", "value", "write_repr_to",
     "write_to"]
  overloaded :=
    ["__eq__", "__init__", "__ne__"]
  constrained :=
    ["_unsafe_nullable", "copied"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable",
     "_enum_has_no_payloads", "_enum_is_exhaustive"]
  types :=
    ["Element", "IteratorOwnedType", "IteratorType", "T", "_DevicePayloadType", "_EnumEltTypeForCase",
     "_InteriorOrigin", "_enum_case_names", "_enum_case_types", "_is_empty_payload", "_type", "device_type"]
  fields :=
    ["_value"]

/-- The members of a tuple. -/
def tupleMembers : Members where
  methods :=
    ["__contains__", "__deinit__", "__eq__", "__ge__", "__getitem_param__", "__gt__", "__hash__", "__le__",
     "__len__", "__lt__", "__ne__", "_compare", "concat", "copy", "deinit_with", "reverse", "write_repr_to",
     "write_to"]
  overloaded :=
    ["__init__"]
  constrained :=
    ["classify_niche", "niche_count", "write_niche"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"]
  types :=
    ["_mlir_type"]
  fields :=
    ["_mlir_value"]

/-- The members of a `StopIteration`. -/
def stopIterationMembers : Members where
  methods :=
    ["__deinit__", "copy", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"]

/-- The members of a `Slice`. -/
def sliceMembers : Members where
  methods :=
    ["__deinit__", "__eq__", "__ne__", "copy", "indices", "write_repr_to", "write_to"]
  overloaded :=
    ["__init__"]
  constants :=
    ["__unsafe_is_trivially_copyable", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"]
  fields :=
    ["end", "start", "step"]

/-- The members of a `FileHandle`. -/
def fileMembers : Members where
  methods :=
    ["__deinit__", "__enter__", "_get_raw_fd", "_niched_field", "_write", "classify_niche", "close",
     "niche_count", "read", "read_bytes", "seek", "write", "write_all", "write_bytes", "write_niche",
     "write_once", "write_string"]
  overloaded :=
    ["__init__"]
  constants :=
    ["__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"]
  types :=
    ["_NichedField", "_kgen_niched_field_name"]
  fields :=
    ["_fd"]

end MojoGrimoire.Check
