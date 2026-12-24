import MojoGrimoire.Core.TypeValue
import MojoGrimoire.Core.Program

/-!
The names in scope in every Mojo program that an assignment without `var`
may not take as its target (#411): the declarations of the standard
library's prelude, every trait among them (#875), and the few names that
Mojo itself puts in scope (#890). The lookup that uses them is the
environment's (`MojoGrimoire.Check.Env`); the check of a struct's
conformances uses the traits (`MojoGrimoire.Check.checkConformances`,
#435). What each other name denotes where a type is expected, a type, a
generic type, a value, a function or an overloaded one, was probed in a
type place and as a type argument (`MojoGrimoire.Check.nameKind`, #1596);
the five `__mlir_` names are the compiler's own and are not classed.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The traits of the standard library's prelude: every trait that the
pinned compiler's prelude imports (#875). Each name was probed as the
constraint `T: NAME & AnyType` of a function's parameter, which the
compiler accepts only for a trait in scope; no other name of the prelude
passes. An assignment without `var` to each is "expression must be
mutable in assignment", and an augmented one "expression must be mutable
for in-place operator destination". They are also the traits a struct
may declare (#435): each was probed as the only conformance of a struct
with one `Int` field, which the compiler accepts, or rejects only for a
requirement the struct does not implement, which the model does not check
(#857). A conformance of none of these names is the compiler's "use of
unknown declaration", `unknownVariable`. -/
def preludeTraits : List Name :=
  ["Absable", "AnyType", "Boolable", "Comparable", "Copyable", "Defaultable", "Deinitable",
   "Equatable", "Floatable", "FloatableRaising", "Hashable", "Identifiable",
   "ImplicitlyCopyable", "Indexer", "Intable", "IntableRaising", "Iterable", "IterableOwned",
   "Iterator", "KeyElement", "Movable", "RegisterPassable", "ReversibleRange", "Roundable",
   "Sized", "SizedRaising", "TrivialRegisterPassable", "Writable", "Writer"]

/-- The names in scope in every program that are not traits and that an
assignment without `var` may not take as its target (#890): the types,
aliases, functions and values of the standard library's prelude, the
package `std`, and the names that the compiler itself defines,
`__mlir_attr`, `__mlir_deferred_attr`, `__mlir_deferred_type`, `__mlir_op`,
`__mlir_type` and `__is_run_in_comptime_interpreter`. Every identifier of
the pinned compiler's `std.mojoc` and of its executables was probed as
`NAME = 1` and as `NAME += 1` in a function: these names and
`preludeTraits` are exactly those it reports as "expression must be
mutable in assignment", and "expression must be mutable for in-place
operator destination", but `List`, which the parser reads as a type and not
as a name. -/
def preludeNonTraits : List Name :=
  ["AddressSpace", "AnyOrigin", "Array", "BFloat16", "Bool", "BorrowedFileDescriptor", "Byte",
   "Codepoint", "DType", "Dict", "Error", "FileHandle", "Float16", "Float32", "Float4_e2m1fn",
   "Float64", "Float8_e4m3fn", "Float8_e4m3fnuz", "Float8_e5m2", "Float8_e5m2fnuz",
   "Float8_e8m0fnu", "FloatLiteral", "ImmOpaquePointer", "ImmOrigin", "ImmPointer", "ImmSpan",
   "ImmStaticOrigin", "ImmStringSlice", "ImmStringSpan", "ImmUnsafeAnyOrigin",
   "ImmUntrackedOrigin", "ImmutAnyOrigin", "InlineLevel", "Int", "Int128", "Int16", "Int256",
   "Int32", "Int64", "Int8", "IntLiteral", "MutAnyOrigin", "MutOpaquePointer", "MutOrigin",
   "MutPointer", "MutSpan", "MutUnsafeAnyOrigin", "MutUntrackedOrigin", "Never", "None",
   "NoneType", "OpaquePointer", "Optional", "OptionalImmPointer", "OptionalMutPointer",
   "OptionalPointer", "Origin", "OriginSet", "ParameterList", "Pointer", "RawFileDescriptor",
   "SIMD", "SIMDLength", "Scalar", "Slice", "Some", "SomeTypeList", "Span", "StaticString",
   "StopIteration", "String", "StringLiteral", "StringSlice", "StringSpan", "Tuple", "TypeList",
   "UInt", "UInt128", "UInt16", "UInt256", "UInt32", "UInt64", "UInt8", "UnsafeAnyOrigin",
   "UntrackedOrigin", "VariadicList", "VariadicPack", "__is_run_in_comptime_interpreter",
   "__mlir_attr", "__mlir_deferred_attr", "__mlir_deferred_type", "__mlir_op", "__mlir_type",
   "abs", "all", "alloc", "any", "ascii", "atof", "atol", "bin", "breakpoint", "chr",
   "debug_assert", "deinit", "divmod", "doc_hidden", "enumerate", "filter", "hash", "hash_bytes",
   "hex", "index", "input", "iter", "len", "map", "materialize", "max", "min", "next", "oct", "open",
   "ord", "partition", "pow", "print", "range", "rebind", "rebind_var", "reflect", "repr",
   "reversed", "round", "slice", "sort", "std", "swap", "zip"]

/-- The names of `preludeNonTraits` that are types a value may have, as
the pinned compiler takes them, each probed as a variable's annotation
and as `List`'s element type, both of which it accepts (#1596). The model
has values of `Int`, `Bool`, `String` and `Error` among them. -/
def preludeTypes : List Name :=
  ["AddressSpace", "BFloat16", "Bool", "Byte", "Codepoint", "DType", "Error", "FileHandle",
   "Float16", "Float32", "Float4_e2m1fn", "Float64", "Float8_e4m3fn", "Float8_e4m3fnuz",
   "Float8_e5m2", "Float8_e5m2fnuz", "Float8_e8m0fnu", "InlineLevel", "Int", "Int128", "Int16",
   "Int256", "Int32", "Int64", "Int8", "Never", "NoneType", "OriginSet", "RawFileDescriptor",
   "SIMDLength", "Slice", "StaticString", "StopIteration", "String", "UInt", "UInt128", "UInt16",
   "UInt256", "UInt32", "UInt64", "UInt8"]

/-- The names of `preludeNonTraits` that are generic types, or a generic
function's result type, whose parameters a type place must bind: the
pinned compiler rejects each as a variable's annotation, as `Array` is
with "`'Array[_, _]' is not concrete`", `invalidType`, and as
`List`'s element type, a value of the wrong type for the parameter,
`typeMismatch` (#1596). -/
def preludeGenerics : List Name :=
  ["Array", "BorrowedFileDescriptor", "Dict", "FloatLiteral", "ImmOpaquePointer", "ImmOrigin",
   "ImmPointer", "ImmSpan", "ImmStringSlice", "ImmStringSpan", "IntLiteral", "MutOpaquePointer",
   "MutOrigin", "MutPointer", "MutSpan", "OpaquePointer", "Optional", "OptionalImmPointer",
   "OptionalMutPointer", "OptionalPointer", "Origin", "ParameterList", "Pointer", "SIMD", "Scalar",
   "Some", "Span", "StringLiteral", "StringSlice", "StringSpan", "Tuple", "TypeList",
   "VariadicList", "VariadicPack", "reflect"]

/-- The generic types that a file must import, which are like those of the
prelude there. In a file that does not, the parser gives their names a mark,
so that they are of nothing. -/
def collectionGenerics : List Name :=
  ["BinaryHeap", "BitSet", "Counter", "Deque", "IndexList", "LinkedList", "Set", "StaticTuple"]

/-- The names of the prelude's types that are structs of their own. The others,
such as `Int` and `StringSlice`, are other names for a type. Only these name a
type where they stand alone after `except`, each probed there (#1918). -/
def preludeStructs : List Name :=
  ["AddressSpace", "Array", "Bool", "BorrowedFileDescriptor", "Codepoint", "DType", "Dict", "Error",
   "FileHandle", "FloatLiteral", "InlineLevel", "IntLiteral", "List", "NoneType", "Optional",
   "Origin", "ParameterList", "Pointer", "RawFileDescriptor", "SIMD", "SIMDLength", "Slice", "Span",
   "StopIteration", "String", "StringLiteral", "StringSpan", "Tuple", "TypeList", "VariadicList",
   "VariadicPack"]

/-- The names of `preludeNonTraits` that are compile-time values but no
function: the origins, `SomeTypeList` and the package `std`. Each is
"expected a type, not a value", `valueAsType`, as a variable's annotation,
and `typeMismatch` as `List`'s element type (#1596). -/
def preludeValues : List Name :=
  ["AnyOrigin", "ImmStaticOrigin", "ImmUnsafeAnyOrigin", "ImmUntrackedOrigin", "ImmutAnyOrigin",
   "MutAnyOrigin", "MutUnsafeAnyOrigin", "MutUntrackedOrigin", "SomeTypeList", "UnsafeAnyOrigin",
   "UntrackedOrigin", "std"]

/-- The functions of the prelude declared once: each is a value where a
type is expected, `valueAsType`, as a variable's annotation, and
`typeMismatch` as `List`'s element type, as a function of the program
declared once is (#1596). -/
def preludeFunctions : List Name :=
  ["abs", "alloc", "ascii", "atof", "atol", "breakpoint", "chr", "deinit", "divmod", "doc_hidden",
   "hash", "hash_bytes", "index", "input", "materialize", "next", "open", "partition", "print",
   "rebind_var", "swap"]

/-- The overloaded functions of the prelude: each is "cannot form a
reference to overloaded declaration", `ambiguousCall`, as a variable's
annotation, and "cannot convert function to non-function type 'AnyType'",
`typeMismatch`, as `List`'s element type, as an overloaded function of the
program is (#1596). -/
def preludeOverloaded : List Name :=
  ["all", "any", "bin", "debug_assert", "enumerate", "filter", "hex", "iter", "len", "map", "max",
   "min", "oct", "ord", "pow", "range", "rebind", "repr", "reversed", "round", "slice", "sort",
   "zip"]

/-- The names of `preludeNonTraits` that are values known only when the
program runs, as a variable's are: "cannot use a dynamic value in type
specification", `valueAsType`, in a type place and as a type argument
alike (#1596). -/
def preludeDynamic : List Name :=
  ["__is_run_in_comptime_interpreter"]

/-- The names that an assignment without `var` may not take as its target,
as the pinned compiler says, "expression must be mutable in assignment"
(#411): those that are not traits, `preludeNonTraits` (#890), and the
traits, `preludeTraits` (#875). A name of no declaration is the compiler's
"implicit declaration", which has no class. -/
def preludeNames : List Name :=
  preludeNonTraits ++ preludeTraits

/-- The names of `preludeNonTraits` that are values whose type has neither
`__getitem__` nor `__setitem__`, each with its type where the model has
one: `None`; `__is_run_in_comptime_interpreter`, a `Bool`; the origins
`ImmStaticOrigin`, `ImmUnsafeAnyOrigin`, `ImmUntrackedOrigin`,
`ImmutAnyOrigin`, `MutAnyOrigin`, `MutUnsafeAnyOrigin` and
`MutUntrackedOrigin`; and the package `std`. The compiler reports a
subscript of one, assigned to, as "'T' is not subscriptable", before the
subscript's indices and the value. -/
def unsubscriptablePreludeNames : List (Name × Ty) :=
  [("None", .noneType), ("__is_run_in_comptime_interpreter", .bool),
   ("ImmStaticOrigin", .unknown), ("ImmUnsafeAnyOrigin", .unknown),
   ("ImmUntrackedOrigin", .unknown), ("ImmutAnyOrigin", .unknown), ("MutAnyOrigin", .unknown),
   ("MutUnsafeAnyOrigin", .unknown), ("MutUntrackedOrigin", .unknown), ("std", .unknown)]

/-- The names of `preludeNonTraits` whose assignment types its value before
it reports that the name may not change: `None` and
`__is_run_in_comptime_interpreter`. The compiler reports `None = zz` as
"use of unknown declaration 'zz'", where it reports `len = zz` as
"expression must be mutable in assignment"; an augmented assignment,
`None += zz`, reports the name first, as for any other. The model reports
first only a name of the value that names nothing in scope: the value's
other errors, which the compiler also reports first, are #942's. -/
def valueFirstPreludeNames : List Name :=
  ["None", "__is_run_in_comptime_interpreter"]

/-- The parameters of the standard library's `range` called with `n`
arguments, each a value of the type `elem` taken `read`: `end`; `start` and `end`; or
`start`, `end` and `step`. With no argument it has one, and with more than
three it has three; the checker rejects a wrong number of arguments. -/
def rangeParams (n : Nat) (elem : Ty := .int) : List Param :=
  (match n with
    | 0 | 1 => ["end"]
    | 2 => ["start", "end"]
    | _ => ["start", "end", "step"]).map (⟨.read, ·, elem⟩)

/-- The traits that the trait `k` of the prelude inherits: `Comparable` is
`Equatable`, and a `KeyElement` can be moved, hashed and compared for
equality. -/
def preludeParents (k : Name) : List Name :=
  if k == "Comparable" then ["Equatable"]
  else if k == "KeyElement" then ["Movable", "Hashable", "Equatable"] else []

/-- Whether a pointer or a view of kind `l`, whose elements have the type `u`,
meets the trait `k`; `elements` says whether these do. A pointer is a number to
its traits, whatever it points to, and a view has the traits that its elements
give a list (#1822). -/
def refConforms (u : Ty) (l : ListTraversal) (elements : Bool) (k : Name) : Bool :=
  let copied := ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "RegisterPassable", "TrivialRegisterPassable"]
  let compared := ["Writable", "Equatable", "Hashable", "KeyElement"]
  match l with
  | .pointer .. => (copied ++ ["Writable", "Equatable", "Comparable", "Intable"]).contains k
  | .view _ | .held .. => (copied ++ ["Boolable", "Defaultable"]).contains k ||
    if u == .struct "$text" then compared.contains k else
      ["Sized", "Iterable"].contains k || (compared.contains k && elements)
  | _ => false

/-- The traits of the prelude that `Int` and the other number types conform to. -/
def intTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Stringable",
   "Representable", "Equatable", "Comparable", "Hashable", "Boolable", "Intable", "Indexer",
   "Absable", "Defaultable", "KeyElement", "RegisterPassable", "TrivialRegisterPassable", "Sized"]

/-- The traits of the prelude that `Bool` conforms to. -/
def boolTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Stringable",
   "Representable", "Equatable", "Comparable", "Hashable", "Boolable", "Intable", "Defaultable",
   "KeyElement", "RegisterPassable", "TrivialRegisterPassable"]

/-- The traits of the prelude that `String` conforms to. -/
def stringTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Stringable", "Representable",
   "Equatable", "Comparable", "Hashable", "Boolable", "Defaultable", "KeyElement", "Writer"]

/-- The traits of the prelude that `Error` conforms to. -/
def errorTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable"]

/-- The traits of the prelude that `StaticString`, the type of a text of the
compiler, conforms to. -/
def staticStringTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Equatable", "Hashable",
   "Boolable", "Defaultable", "KeyElement", "RegisterPassable", "TrivialRegisterPassable"]

end MojoGrimoire.Check
