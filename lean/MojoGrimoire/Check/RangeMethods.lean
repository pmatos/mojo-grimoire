import MojoGrimoire.Check.MethodSignature
import MojoGrimoire.Check.Quick.Functions

/-!
The signatures of the methods of a range (#239), which stand beside those
of a list and an array (`MojoGrimoire.Check.MethodSignature`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Look up a range method by name before specializing its signature.
Only the strided initializer depends on the argument count. Its fourth
argument, the exhaustion flag, is optional (#239). -/
def rangeMethodBuilder : Name → Option (RangeType → Nat → Signature)
  | "__iter__" => some fun r _ => copySig r.ty
  | "__len__" => some fun r _ => { (copySig r.ty) with result := .int }
  | "__next__" => some fun r _ => ⟨some ⟨.mutable, "self", r.ty⟩, [], r.elem, none, false⟩
  | "__getitem__" => some fun r _ =>
    { (copySig r.ty) with params := [⟨.read, "idx", .int⟩], result := r.elem }
  | "__init__" => some fun r n =>
    let fields := match r.form with
      | .zero => r.fields.tail
      | .sequential => r.fields
      | .strided => r.fields.take (if n == 4 then 4 else 3)
    { (copySig r.ty) with params := fields.map fun (name, t) => ⟨.read, name, t⟩ }
  | "__deinit__" => some fun r _ => { (copySig r.ty) with result := .noneType }
  | _ => none

/-- A bound method cannot be assigned as a field. Ranges also have the
ordinary `copy` method that is available to copyable types. -/
def boundRangeMethod (m : Name) : Bool :=
  m == "copy" || (rangeMethodBuilder m).isSome

/-- The signature for this receiver type and argument count. -/
def rangeMethod (r : RangeType) (m : Name) (n : Nat) : Option Signature :=
  (rangeMethodBuilder m).map fun build => build r n

end MojoGrimoire.Check
