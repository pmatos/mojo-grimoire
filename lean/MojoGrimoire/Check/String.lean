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
