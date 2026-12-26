import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Check.TextOps
import MojoGrimoire.Check.ViewMethods
import MojoGrimoire.Check.TextArgCode
import MojoGrimoire.Check.TextGather
import MojoGrimoire.Check.TextIters
import MojoGrimoire.Check.TextViewOps
import MojoGrimoire.Core.StringFormat

/-!
Signatures for stored String values (#238). A String method can take a
computed receiver, as in `String(n).upper().byte_length()`. Use an ordinary
call with the receiver as its first argument. The same conventions apply
to a place, a returned reference and an intermediate value. In particular
`+=` takes one mutable location and borrows its other operand.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Where a padding method puts the text: at the right, at the left or
in the middle of its width. -/
inductive JustifySide where
  | right
  | left
  | center
  deriving DecidableEq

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
  | count
  | countCodepoints
  | isUpper
  | isLower
  | isAsciiDigit
  | repeat
  | justify (side : JustifySide)
  | replace
  /-- `join` of the elements of a list or an array of type `t`. -/
  | join (t : Ty)
  /-- `format` of arguments of the types `ts`. -/
  | format (ts : List Ty)
  /-- One of the operations of `TextOp` (#1820). -/
  | text (op : TextOp)
  /-- One of the operations that give a view of the text (#1820). -/
  | view (op : ViewOp)
  /-- One of the operations that cut the text into a list of views, which are
  parts of what never dies when `lasting` (#1820). -/
  | pieces (op : PieceOp) (lasting : Bool)
  /-- An operation on an iterator over the text (#1820). -/
  | iter (op : IterOp)
  /-- An operation on a list of views that a comprehension fills (#1820). -/
  | gather (op : GatherOp)
  /-- One of the operations that change the text in place (#1820). -/
  | change (op : TextChange)

/-- The callee's method name of a writer of text `m`, `join` or
`format`, called with arguments of the types `ts`: `m` and `$`, then the
code of each type ended by `|`, as `format$i|s|`. -/
def textWriterMethod (m : Name) (ts : List Ty) : Option Name := do
  let codes ← ts.mapM textArgCode
  pure (m ++ "$" ++ String.join (codes.map (· ++ "|")))

/-- The operation of the method name `m` of a writer of text, with the
codes of its arguments (`textWriterMethod`): `join` of one list or array, or of a view of one (#1820),
and `format` of any number of arguments. -/
def textWriterOp (m : Name) : Option StringOp := do
  let base :: rest := m.splitOn "$" | none
  let [codes] := rest | none
  let ts ← ((codes.splitOn "|").dropLast).mapM textArgOfCode
  match base, ts with
  | "join", [t@(.list _)] | "join", [t@(.array ..)] | "join", [t@(.listIter _ (.view _))] => pure (.join t)
  | "format", ts => pure (.format ts)
  | _, _ => none

/-- The writer of text, `join` or `format`, that the method name `m`
names, with or without the codes of its arguments. -/
def textWriterBase (m : Name) : Option Name :=
  let base := (m.splitOn "$").headD m
  if base == "join" || base == "format" then some base else none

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
  | "count" => some .count
  | "count_codepoints" => some .countCodepoints
  | "isupper" => some .isUpper
  | "islower" => some .isLower
  | "is_ascii_digit" => some .isAsciiDigit
  | "__mul__" => some .repeat
  | "ascii_rjust" => some (.justify .right)
  | "ascii_ljust" => some (.justify .left)
  | "ascii_center" => some (.justify .center)
  | "replace" => some .replace
  | m => textWriterOp m <|> (TextOp.ofMethod m).map .text <|> (ViewOp.ofMethod m).map .view <|> pieces m <|> (IterOp.ofMethod m).map .iter <|> (GatherOp.ofMethod m).map .gather <|> (TextChange.ofMethod m).map .change <|> (BinOp.ofMethod m).map .compare
where
  /-- The operation of the method name `m` that cuts the text. -/
  pieces (m : Name) : Option StringOp :=
    match m.dropSuffix? lastingMark with
    | some m => (PieceOp.ofMethod m.toString).map (.pieces · true)
    | none => (PieceOp.ofMethod m).map (.pieces · false)

/-- The members of the prelude String, each probed on the pin, that
the model has no operation for yet. A use of one is outside the subset
until it is modelled, by the human's ruling of 2026-12-17 on #243, as
for a list (#911). A name that String lacks stays `unknownAttribute`. -/
def unmodelledStringMembers : List Name :=
  ["_add", "_add_ref", "_alloc", "ascii_letters",
   "ASCII_LETTERS", "ascii_lowercase", "ASCII_LOWERCASE",
   "ascii_uppercase", "ASCII_UPPERCASE",
   "capacity_bytes", "_capacity_field", "_capacity_or_data",
   "classify_niche", "_clear_nul_terminator",
   "ConversionToPythonErrorType", "__deinit__", "digits", "DIGITS",
   "_drop_ref", "_flag_has_nul_terminator", "FLAG_HAS_NUL_TERMINATOR",
   "_flag_is_inline", "FLAG_IS_INLINE", "_flag_is_ref_counted",
   "FLAG_IS_REF_COUNTED", "__fspath__", "grapheme_indices", "__hash__", "_has_nul_terminator", "hex_digits",
   "HEX_DIGITS", "_iadd", "__init__", "_inline_capacity",
   "INLINE_CAPACITY", "_inline_length_mask", "INLINE_LENGTH_MASK",
   "_inline_length_start", "INLINE_LENGTH_START", "_inline_string",
   "_InteriorOrigin", "_interior_slice", "_is_inline", "_is_ref_counted",
   "_is_unique", "__iter__", "_len_or_data", "niche_count",
   "_niche_flags", "oct_digits", "OCT_DIGITS", "printable", "PRINTABLE",
   "_ptr_or_data", "punctuation", "PUNCTUATION", "__radd__",
   "_realloc_mutable", "_refcount", "_ref_count_size", "REF_COUNT_SIZE",
   "resize",
   "__reversed__", "_set_byte_length", "_set_nul_terminated",
   "_set_ref_counted", "split", "split_at_grapheme",
   "to_python_object", "_unsafe_append_byte",
   "unsafe_as_bytes_mut", "_unsafe_ptr",
   "write_niche", "write_repr_to", "write_string", "write_to"]

/-- The methods of a String that give a pointer to its first byte: one that
only reads the text, one that may change it (#1903), and one for a C function
(#1907). -/
def textPointers : List Name := ["unsafe_ptr", "unsafe_ptr_mut", "as_c_string_span"]

/-- Whether only a view of a text has the operation as a method (#1820). -/
def StringOp.onlyView : StringOp → Bool
  | .text op => op.onlyView
  | _ => false

/-- Whether the prelude String declares the member `m`, modelled or
not. Its `__len__` is declared only to say that a text has several lengths. -/
def stringHasMember (m : Name) : Bool :=
  (StringOp.ofMethod m).any (!·.onlyView) || givesParts m || m == "write" || textPointers.contains m || (textWriterBase m).isSome ||
    unmodelledStringMembers.contains m || m == "__len__"

/-- The members of the prelude String that are not methods: constants,
private fields and a type, each probed on the pin, which give a value or
a type when named without a call (`string-members/bound*.cases.json`).
Their types are ones the model lacks, so they stay outside the subset. -/
def stringValueMembers : List Name :=
  ["ascii_letters", "ASCII_LETTERS", "ascii_lowercase", "ASCII_LOWERCASE",
   "ascii_uppercase", "ASCII_UPPERCASE", "_capacity_or_data",
   "ConversionToPythonErrorType", "digits", "DIGITS",
   "_flag_has_nul_terminator", "FLAG_HAS_NUL_TERMINATOR", "_flag_is_inline",
   "FLAG_IS_INLINE", "_flag_is_ref_counted", "FLAG_IS_REF_COUNTED",
   "hex_digits", "HEX_DIGITS", "_inline_capacity", "INLINE_CAPACITY",
   "_inline_length_mask", "INLINE_LENGTH_MASK", "_inline_length_start",
   "INLINE_LENGTH_START", "_InteriorOrigin", "_len_or_data", "_niche_flags",
   "oct_digits", "OCT_DIGITS", "printable", "PRINTABLE", "_ptr_or_data",
   "punctuation", "PUNCTUATION", "_ref_count_size", "REF_COUNT_SIZE"]

/-- The methods of the prelude String that it overloads, each probed on
the pin: one named without a call is a reference to an overloaded
declaration (`ambiguousCall`, rule 2 of #1596). -/
def overloadedStringMembers : List Name :=
  ["__eq__", "__ne__", "__init__", "lstrip", "rstrip", "strip", "split", "resize", "write"]

/-- A private callee cannot be shadowed by a local or a declaration.
Keep its name distinct from the dotted name of a user method. -/
def stringCallee (method : Name) : Name := "$String$" ++ method

/-- The callee of `p += e` on a String. Unlike an explicit call of
`__iadd__`, the operator requires a mutable destination before it
checks its operand. -/
def stringInPlace : Name := stringCallee "+="

/-- The callee of the method `method` of a literal receiver. A literal
has its own members. -/
def stringLiteralCallee (method : Name) : Name := "$StringLiteral$" ++ method

/-- The type of a variable that a value of type `t`, the inferred `e`,
initializes: a literal becomes a String, unless `e` is an explicit
copy of a literal, which keeps the literal type (#238). -/
def materialized (e : Expr) : Option Ty → Option Ty
  | some (.str s) => match e with
    | .call f _ => if f == stringLiteralCallee "copy" then some (.str s) else some .string
    | _ => some .string
  | t => t

/-- The callee of the method `method` of a literal reached by an
operator. Only the operator is overloaded: a named call such as
`"ab".__add__(1)` has a single candidate. -/
def literalOperatorCallee (method : Name) : Name := "$StringLiteralOp$" ++ method

/-- Whether `f` is the callee of an operator on a literal. -/
def literalOperatorCall (f : Name) : Bool := f.startsWith "$StringLiteralOp$"

/-- Whether `f` is the callee of a method of a literal receiver. -/
def stringLiteralCall (f : Name) : Bool :=
  f.startsWith "$StringLiteral$" || literalOperatorCall f

/-- The callee of `p *= e` on a String or, when `literal`, on a
literal-typed place. -/
def textMulInPlace (literal : Bool) : Name :=
  if literal then stringLiteralCallee "*=" else stringCallee "*="

/-- Whether `f` is the callee of an in-place operator, on a struct or
on text. -/
def inPlaceCall (f : Name) : Bool :=
  inPlaceCallee f || (viewedArgs f).1 == stringInPlace || f == textMulInPlace true || f == textMulInPlace false

/-- Whether a literal has the String operation of the method `m`: all
but the in-place append, `replace` and those that `TextOp.onLiteral` leaves
out, which a literal lacks. -/
def literalModelled (m : Name) : Bool :=
  match StringOp.ofMethod m with
  | none | some .append | some .replace | some (.change _) => false
  | some (.text op) => op.onLiteral
  | some (.view (.remove _)) | some (.pieces .lines _) => false
  | some (.iter op) => op.piece != "bytes"
  | some _ => true

/-- The members of a literal, each probed on the pin, that the model
has no operation for yet. A use of one is outside the subset until it
is modelled (#238). -/
def unmodelledLiteralMembers : List Name :=
  ["_From", "_is_identical", "__init__", "__fspath__", "__iter__",
   "__reversed__", "__deinit__", "__unsafe_is_trivially_copyable",
   "__unsafe_is_trivially_movable", "__unsafe_is_trivially_deinitable",
   "ConversionToPythonErrorType", "value", "to_python_object", "ptr",
   "as_c_string_span", "as_string_slice", "write_to",
   "write_repr_to", "split"]

/-- Whether a literal declares the member `m`, modelled or not. -/
def literalHasMember (m : Name) : Bool :=
  literalModelled m || givesParts m && m != "bytes" && m != "grapheme_indices" || (textWriterBase m).isSome || unmodelledLiteralMembers.contains m

/-- The members of a literal that are not methods, each probed on the
pin: a type, a value, and the compile-time flags. -/
def literalValueMembers : List Name :=
  ["_From", "ConversionToPythonErrorType", "value",
   "__unsafe_is_trivially_copyable", "__unsafe_is_trivially_movable",
   "__unsafe_is_trivially_deinitable"]

/-- The methods of a literal that it overloads, each probed on the pin. -/
def overloadedLiteralMembers : List Name := ["__init__", "split"]

/-- The error of the method `m` of a String, or of a literal when
`literal`, named without a call, whether the model has an operation for
it or not: a reference to an overloaded declaration is `ambiguousCall`,
and to any other method a closure, `unsupportedBoundMethod`
(`bound*.cases.json` in both string folders). The `__len__` of a String cannot be used in any way. A member that is not a method, or
that the type lacks, has none. -/
def boundTextMember (literal : Bool) (m : Name) : Option CheckError :=
  let (has, values, overloaded) := if literal
    then (literalHasMember m, literalValueMembers, overloadedLiteralMembers)
    else (stringHasMember m, stringValueMembers, overloadedStringMembers)
  if !has || values.contains m then none
  else if m == "__len__" then some .ambiguousStringLength
  else if overloaded.contains m then some (.ambiguousCall m)
  else some (.unsupportedBoundMethod m)

/-- The error of a call of the member `m` of a String, or of a literal when `literal`, that is a value which the
model has: a constant and the member `value` of a literal have no `__call__`, and the type `_From` of a literal
has no initializer without arguments. -/
def calledValue? (literal : Bool) (m : Name) : Option CheckError :=
  let constant := if literal then m == "value" else stringValueMembers.contains m &&
    !["_InteriorOrigin", "ConversionToPythonErrorType"].contains m && !m.endsWith "_or_data"
  if constant then some (.missingMethod .unknown "__call__")
  else if literal && m == "_From" then some (.noMatchingInit .unknown)
  else none

/-- Whether a use of the member `m` of a String, or of a literal when
`literal`, is outside the subset: a member that the model has no
operation for yet, called when `call`, or one named without a call that
is not a method (`boundTextMember`). A call of a constant is an error (`calledValue?`). -/
def textMemberOutside (literal call : Bool) (m : Name) : Bool :=
  (if literal then unmodelledLiteralMembers else unmodelledStringMembers).contains m &&
    (if call then calledValue? literal m else boundTextMember literal m).isNone

/-- The method of a receiver-first call on a String or a literal,
including one whose arguments or name will be rejected. -/
def stringMethod (f : Name) : Option Name :=
  if !f.startsWith "$String" then none else
  let f := (viewedArgs f).1
  if f.startsWith "$String$" then some (f.drop "$String$".length).toString
  else if literalOperatorCall f then some (f.drop "$StringLiteralOp$".length).toString
  else if stringLiteralCall f then some (f.drop "$StringLiteral$".length).toString
  else none

/-- The receiver type of `p *= e` on text, which calls `__imul__`: neither
a String nor a literal declares it, though both declare `__mul__` (#238).
A named call of `__imul__` lacks the attribute instead. -/
def missingInPlace (f : Name) : Option Ty :=
  if f == textMulInPlace true then some (.str "")
  else if f == textMulInPlace false then some .string
  else none

/-- The operation of a named call on a String or a literal, when it has
one. -/
def stringOp (f : Name) : Option StringOp :=
  (stringMethod f).bind fun m =>
    if !stringLiteralCall f then StringOp.ofMethod m
    else if !literalModelled m then none
    else (StringOp.ofMethod m).map fun
      | .text op => .text op.ofLiteral
      | op => op

/-- Whether the operation `op` is an operator, which a literal
overloads: a misfit is then `noMatchingMethod`. -/
def StringOp.overloaded : StringOp → Bool
  | .add | .compare _ | .repeat => true
  | _ => false

/-- The result of the operation `op` on operands of the types `ts`,
receiver first, where it gives a literal: the copy of a literal is the
same literal, and the sum of two literals is the literal of their joined
text (#238). -/
def StringOp.literalResult : StringOp → List (Option Ty) → Option Ty
  | .copy, [some t@(.str _)] => some t
  | .add, [some (.str x), some (.str y)] => some (.str (x ++ y))
  | _, _ => none

/-- The parameter types and conventions of each operation. Inference
supplies any omitted bounds of an affix test, in bytes, and the fill of
a padding method, a space. -/
def StringOp.signature (op : StringOp) : Signature :=
  let read : Param := ⟨.read, "self", .string⟩
  let other : Param := ⟨.read, "other", .string⟩
  let sig (ps : List Param) (r : Ty) : Signature := ⟨none, ps, r, none, false⟩
  let lent : List Param × Ty × Bool → Signature
    | (ps, r, shows) => { sig ps r with origin := if shows then some ["self"] else none }
  match op with
  | .copy | .upper | .lower => sig [read] .string
  | .byteLength | .toInt => sig [read] .int
  | .truth => sig [read] .bool
  | .add => sig [read, other] .string
  | .append => sig [⟨.mutable, "self", .string⟩, other] .noneType
  | .change op => sig [⟨.mutable, "self", .string⟩, op.param] .noneType
  | .compare _ => sig [read, other] .bool
  | .startsWith | .endsWith =>
    sig [read, other, ⟨.read, "start", .int⟩, ⟨.read, "end", .int⟩] .bool
  | .count => sig [read, ⟨.read, "substr", .string⟩] .int
  | .countCodepoints => sig [read] .int
  | .isUpper | .isLower | .isAsciiDigit => sig [read] .bool
  | .repeat => sig [read, ⟨.read, "n", .int⟩] .string
  | .justify _ => sig [read, ⟨.read, "width", .int⟩, ⟨.read, "fillchar", .string⟩] .string
  | .replace => sig [read, ⟨.read, "old", .string⟩, ⟨.read, "new", .string⟩] .string
  | .join t => sig [read, ⟨.read, joinedParam, t⟩] .string
  | .format ts => sig (read :: ts.mapIdx fun i t => ⟨.read, s!"args{i}", t⟩) .string
  | .text op => sig ({ read with ty := op.operand } :: op.params.1) op.params.2
  | .view .bytes => { sig [{ read with conv := .ref }] byteSpan with origin := some ["self"] }
  | .view (.decode _) => { sig [⟨.ref, "self", byteSpan⟩] textSpan with origin := some ["self"] }
  | .view op => { sig (read :: op.params) op.result with origin := some ["self"] }
  | .iter op => lent op.params
  | .gather op => lent op.params
  | .pieces op true => sig (read :: op.params) (.list (op.part true))
  | .pieces op false => { sig (read :: op.params) (.list (op.part false)) with origin := some ["self"] }

/-- The signature of the callee `f`, an operation on a text, where each
argument that is a view takes the place of a `String` (`viewedArgs`). A view
that the operation gives is one of what the view that it is taken from
shows. -/
def stringSig (f : Name) : Option Signature := do
  let sig := (← stringOp f).signature
  let views := (viewedArgs f).2
  return { sig with params := sig.params.mapIdx fun i p =>
    if !views.contains i || p.ty != .string then p
    else { p with ty := textSpan, conv := if i == 0 && sig.origin.isSome then .ref else p.conv } }

/-- Whether the operation `op` can raise, on a `literal` or on any other
text: a conversion to a number, also of a known text, `format`, whose
template is checked before the program runs when it is a literal, those
of `TextOp.raises`, and the view of bytes that are checked. -/
def StringOp.raises (op : StringOp) (literal : Bool) : Bool :=
  match op with
  | .toInt => true
  | .format _ => !literal
  | .text op => op.raises literal
  | .view op => op == .decode true
  | _ => false

/-- Whether the operation `op` takes only a value of a literal type for
its parameter `x`: the fill of a padding method, and what a literal's `find`
looks for, are a `StaticString`, which a literal converts to and a `String` does not (#238). -/
def StringOp.literalParam : StringOp → Name → Bool
  | .justify _, "fillchar" | .text (.find _ true), "substr" => true
  | _, _ => false

end MojoGrimoire.Check
