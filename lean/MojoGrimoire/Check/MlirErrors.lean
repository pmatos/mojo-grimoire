import MojoGrimoire.Check.Errors

/-!
The errors of an operation of inline MLIR (#2505), carried by the name of a callee. The
arguments of its call are what the operation holds before its error, whose own errors come first.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What is wrong with an operation: an attribute or operand given by a name that it does not take, a
`_type` that is no type, a value of another type, a count of operands, a variable
whose value cannot be copied, a type that is made of nothing of its kind, a member that an index does not have, or a text of an operation that
is none, which is found once the function has no other error (`mlirLate?`). -/
inductive MlirFault where
  | keyword
  | value
  | mismatch
  | count
  | copy
  | init
  | member
  | late
  deriving DecidableEq, Repr

/-- The start of the name of the callee that is the fault `k` of an operation. -/
def MlirFault.mark : MlirFault → String
  | .keyword => "$mlir keyword "
  | .value => "$mlir value "
  | .mismatch => "$mlir mismatch "
  | .count => "$mlir count "
  | .copy => "$mlir copy "
  | .init => "$mlir init "
  | .member => "$mlir member "
  | .late => "$mlir late "

/-- The error of the callee `f` when it is the fault of an operation, whose name or type follows. -/
def mlirError? (f : Name) : Option CheckError :=
  if !f.startsWith "$mlir " then none else
  [MlirFault.keyword, .value, .mismatch, .count, .copy, .init, .member, .late].findSome? fun k =>
    (f.dropPrefix? k.mark).map fun x => match k with
      | .keyword | .late => .unexpectedKeyword x.toString
      | .value => .valueAsType x.toString
      | .mismatch => .typeMismatch (.struct "_MlirIndex") .unknown
      | .count => .arityMismatch x.toString 0 0
      | .copy => .implicitCopy (.struct x.toString)
      | .init => .noMatchingInit (.struct x.toString)
      | .member => .unknownAttribute "" x.toString

/-- The callee of the index `v.__mlir_index__()` of a vector `v` of several lanes, as an `Int`. It has none, which is
found once the function is built. -/
def vectorIndex : Name := "$mlir vector"

/-- The callee of such an index when the vector is known as the program is built, as a name of a constant is. -/
def knownVectorIndex : Name := "$mlir known vector"

/-- Whether the callee `f` is a fault that only the last errors of a function come after. -/
def mlirLate (f : Name) : Bool := f.startsWith MlirFault.late.mark

end MojoGrimoire.Check
