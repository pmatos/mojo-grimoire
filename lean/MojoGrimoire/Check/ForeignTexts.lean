import MojoGrimoire.Check.HashCalls
import MojoGrimoire.Check.PointerMethods

/-!
The operations on a text for C, Mojo's `CStringSpan`, and on the number of the
last error (#2086). No program can write their names: `len(p)` and the other
uses of a text for C become calls of them
(`MojoGrimoire.Parse.foreignTextCall`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type of a text for C whose bytes are never given back, such as that of
a literal. -/
def lastingForeignText : Ty := .listIter foreignText (.pointer .reading .static)

/-- The operation that gives a text for C with the bytes of a literal. -/
def literalForeign : Name := "$literalForC"

/-- The operation that gives the length of a text for C. -/
def foreignLength : Name := "$foreignLength"

/-- The operation that gives a text for C as a `String`. -/
def foreignString : Name := "$foreignString"

/-- The operation that gives the `repr` of a text for C. -/
def foreignRepr : Name := "$foreignRepr"

/-- The operation that compares two texts for C. -/
def foreignSame : Name := "$foreignSame"

/-- The signature of the callee `f` when it is an operation of this file. -/
def foreignSig (f : Name) : Option Signature :=
  let taking (n : Nat) (r : Ty) : Option Signature :=
    some ⟨none, (List.range n).map fun k => anyPointer foreignText s!"a{k}", r, none, false⟩
  if f == literalForeign then some (readingSig [.string] lastingForeignText)
  else if f == foreignLength then taking 1 .int
  else if f == foreignString || f == foreignRepr then taking 1 .string
  else if f == foreignSame then taking 2 .bool
  else match f with
    | "$errorNumber" => some (readingSig [] (.num (.int .int32)))
    | "$setErrorNumber" => some (readingSig [.num (.int .int32)] .noneType)
    | "$errorMessage" => some (readingSig [.num (.int .int32)] .string)
    | _ => none

end MojoGrimoire.Check
