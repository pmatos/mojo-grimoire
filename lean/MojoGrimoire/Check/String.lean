import MojoGrimoire.Check.MethodSignature

/-!
Signatures for stored String values (#238). A String method can take a
computed receiver, as in `String(n).upper().byte_length()`. Use an ordinary
call with the receiver as its first argument. The same conventions apply
to a place, a returned reference and an intermediate value. In particular
`+=` takes one mutable location and borrows its other operand.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- String operations with a result or an effect. The positional
ambiguities have no operation, since the text supplies no default unit. -/
inductive StringOp where
  | copy
  | upper
  | lower
  | byteLength
  | startsWith
  | endsWith
  | toInt
  | truth
  | add
  | append
  | compare (op : BinOp)

/-- A String operation by its method name. -/
def StringOp.ofMethod : Name → Option StringOp
  | "copy" => some .copy
  | "upper" => some .upper
  | "lower" => some .lower
  | "byte_length" => some .byteLength
  | "startswith" => some .startsWith
  | "endswith" => some .endsWith
  | "__int__" => some .toInt
  | "__bool__" => some .truth
  | "__add__" => some .add
  | "__iadd__" | "+=" => some .append
  | m => (BinOp.ofMethod m).map .compare

/-- The members of the prelude String, each probed on the pin, that
the model has no operation for yet. A use of one is outside the subset
until it is modelled, by the human's ruling of 2026-12-17 on #243, as
for a list (#911). A name that String lacks stays `unknownAttribute`. -/
def unmodelledStringMembers : List Name :=
  ["_add", "_add_ref", "_alloc", "append", "as_bytes", "ascii_center",
   "ascii_letters", "ASCII_LETTERS", "ascii_ljust", "ascii_lowercase",
   "ASCII_LOWERCASE", "ascii_rjust", "ascii_uppercase", "ASCII_UPPERCASE",
   "as_c_string_span", "bytes", "capacity_bytes", "_capacity_field",
   "_capacity_or_data", "classify_niche", "_clear_nul_terminator",
   "codepoints", "codepoint_slices", "codepoint_slices_reversed",
   "__contains__", "ConversionToPythonErrorType", "count",
   "count_codepoints", "count_graphemes", "__deinit__", "digits", "DIGITS",
   "_drop_ref", "find", "_flag_has_nul_terminator",
   "FLAG_HAS_NUL_TERMINATOR", "_flag_is_inline", "FLAG_IS_INLINE",
   "_flag_is_ref_counted", "FLAG_IS_REF_COUNTED", "__float__", "format",
   "__fspath__", "grapheme_indices", "graphemes", "graphemes_reversed",
   "__hash__", "_has_nul_terminator", "hex_digits", "HEX_DIGITS", "_iadd",
   "__init__", "_inline_capacity", "INLINE_CAPACITY", "_inline_length_mask",
   "INLINE_LENGTH_MASK", "_inline_length_start", "INLINE_LENGTH_START",
   "_inline_string", "_InteriorOrigin", "_interior_slice", "is_ascii_digit",
   "is_ascii_printable", "is_ascii_whitespace", "_is_inline", "islower",
   "_is_ref_counted", "_is_unique", "isupper", "__iter__", "join",
   "_len_or_data", "lstrip", "__mul__", "niche_count", "_niche_flags",
   "oct_digits", "OCT_DIGITS", "printable", "PRINTABLE", "_ptr_or_data",
   "punctuation", "PUNCTUATION", "__radd__", "_realloc_mutable", "_refcount",
   "_ref_count_size", "REF_COUNT_SIZE", "removeprefix", "removesuffix",
   "replace", "reserve_bytes", "resize", "__reversed__", "rfind", "rstrip",
   "_set_byte_length", "_set_nul_terminated", "_set_ref_counted", "split",
   "split_at_grapheme", "splitlines", "strip", "to_python_object",
   "_unsafe_append_byte", "unsafe_as_bytes_mut", "_unsafe_ptr", "unsafe_ptr",
   "unsafe_ptr_mut", "write", "write_niche", "write_repr_to", "write_string",
   "write_to"]

/-- Whether the prelude String declares the member `m`, modelled or
not. -/
def stringHasMember (m : Name) : Bool :=
  (StringOp.ofMethod m).isSome || unmodelledStringMembers.contains m

/-- A private callee cannot be shadowed by a local or a declaration.
Keep its name distinct from the dotted name of a user method. -/
def stringCallee (method : Name) : Name := "$String$" ++ method

/-- The callee of `p += e` on a String. Unlike an explicit call of
`__iadd__`, the operator requires a mutable destination before it
checks its operand. -/
def stringInPlace : Name := stringCallee "+="

/-- Whether `f` is the callee of an in-place operator, on a struct or a
String. -/
def inPlaceCall (f : Name) : Bool := inPlaceCallee f || f == stringInPlace

/-- The method of a receiver-first String call, including one whose
arguments or name will be rejected. -/
def stringMethod (f : Name) : Option Name :=
  if f.startsWith "$String$" then some (f.drop "$String$".length).toString else none

/-- The operation of a named String call, when it has one. -/
def stringOp (f : Name) : Option StringOp :=
  (stringMethod f).bind StringOp.ofMethod

/-- The parameter types and conventions of each operation. Inference
supplies any omitted bounds of an affix test, in bytes. -/
def StringOp.signature (op : StringOp) : Signature :=
  let read : Param := ⟨.read, "self", .string⟩
  let other : Param := ⟨.read, "other", .string⟩
  let sig (ps : List Param) (r : Ty) : Signature := ⟨none, ps, r, none, false⟩
  match op with
  | .copy | .upper | .lower => sig [read] .string
  | .byteLength | .toInt => sig [read] .int
  | .truth => sig [read] .bool
  | .add => sig [read, other] .string
  | .append => sig [⟨.mutable, "self", .string⟩, other] .noneType
  | .compare _ => sig [read, other] .bool
  | .startsWith | .endsWith =>
    sig [read, other, ⟨.read, "start", .int⟩, ⟨.read, "end", .int⟩] .bool

end MojoGrimoire.Check
