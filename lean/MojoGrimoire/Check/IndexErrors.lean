import MojoGrimoire.Check.Errors

/-!
Errors of a subscript that stands inside a type, carried to the point where the
name of that type is looked up.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The prefixes for operator errors inside a subscript in a type.
Preserve the Boolean receiver, as for a failed Boolean subscript.
The core has no type for the value of a type name. -/
def indexMissing (receiver : Ty) : Name :=
  if receiver == .bool then "$indexBool:" else "$indexMethod:"

def indexNoMatch : Name := "$indexNoMatch:"

def indexCall : Name := "$indexCall:"

/-- Recover a signature or argument error of a method used within
a type. A variable, operator or getter name contains no colon. -/
def indexCallError (x : Name) : Option CheckError := do
  let rest ← x.dropPrefix? indexCall
  match rest.toString.splitOn ":" with
  | ["arity", m, expected, actual] => pure (.arityMismatch m (← expected.toNat?) (← actual.toNat?))
  | ["immutable", n] => pure (.immutablePlace (.var n))
  | ["trait", s, t] => pure (.traitConformance s t)
  | ["value", n] => pure (.valueAsType n)
  | ["duplicate", n] => pure (.duplicate n)
  | ["recursive", n] => pure (.recursiveStruct n)
  | ["self", n] => pure (.invalidSelf n)
  | ["return", n] => pure (.invalidReturn n)
  | ["convention", n] => pure (.invalidConvention n)
  | ["origin", n] => pure (.invalidOrigin n)
  | ["escape", n] => pure (.escapingReference n)
  | ["manager", n] => pure (.consumingManager n)
  | ["exclusive", n] => pure (.argumentExclusivity (.var n))
  | ["type", n] => pure (.typeAsValue n)
  | _ => none

/-- Carry a malformed type from a callee's signature to the point
of lookup, without splicing its parameter list into the caller's.
The private parameter name cannot occur in source, and its type is
itself invalid. The result holds the original error payload. -/
def indexInvalidType (t : Ty) : Ty :=
  .fn (.cons (some "$index") .read (hiddenTy "$invalid") .nil) t .plain

def isIndexInvalid (ps : FnParams) (effect : Effect) : Bool :=
  Ty.fn ps .unknown effect == indexInvalidType .unknown

/-- Carry an index error to the position of its enclosing type.
Keep an unknown name so ordinary name resolution reports it there. -/
def indexErrorType : CheckError → Ty
  | .unknownVariable x => .struct x
  | .valueAsType x => hiddenTy (indexCall ++ "value:" ++ x)
  | .notAList (.struct s) => hiddenTy ("$indexStruct:" ++ s)
  | .notAList .bool => hiddenTy "$indexBool"
  | .notAList .noneType => hiddenTy "$indexNone"
  | .missingMethod (.struct s) "__getitem__" => hiddenTy ("$setterOnly:" ++ s)
  | .missingMethod .int "__call__" => hiddenTy "$callInt"
  | .missingMethod t m => hiddenTy (indexMissing t ++ m)
  | .noMatchingMethod m => hiddenTy (indexNoMatch ++ m)
  | .ambiguousStringIndex => hiddenTy "$indexString"
  | .arityMismatch m n k => hiddenTy s!"{indexCall}arity:{m}:{n}:{k}"
  | .immutablePlace p => hiddenTy (indexCall ++ "immutable:" ++ if let .var x := p then x else "_")
  | .traitConformance s t => hiddenTy s!"{indexCall}trait:{s}:{t}"
  | .duplicate x => hiddenTy (indexCall ++ "duplicate:" ++ x)
  | .recursiveStruct x => hiddenTy (indexCall ++ "recursive:" ++ x)
  | .invalidSelf m => hiddenTy (indexCall ++ "self:" ++ m)
  | .invalidReturn m => hiddenTy (indexCall ++ "return:" ++ m)
  | .invalidConvention m => hiddenTy (indexCall ++ "convention:" ++ m)
  | .invalidOrigin m => hiddenTy (indexCall ++ "origin:" ++ m)
  | .escapingReference m => hiddenTy (indexCall ++ "escape:" ++ m)
  | .consumingManager s => hiddenTy (indexCall ++ "manager:" ++ s)
  | .argumentExclusivity (.var x) => hiddenTy (indexCall ++ "exclusive:" ++ x)
  | .typeAsValue x => hiddenTy (indexCall ++ "type:" ++ x)
  | .invalidType t => indexInvalidType t
  | _ => hiddenTy "$indexType"

end MojoGrimoire.Check
