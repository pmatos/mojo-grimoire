import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Core.StaticTuple
import MojoGrimoire.Core.Variant
import MojoGrimoire.Core.Vector
import MojoGrimoire.Interp.Value

/-!
Values of compile time that a call of their type gives.

No literal gives a vector, a static tuple or a variant, but a call of the type
with the values that it holds does: `SIMD[DType.int32, 2](1, 2)`. No code of the
program runs in it, so a constant of such a type stands in the program as that
call.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- What a call of the type `s` takes that gives the value with the
fields `fs`, with the type of each, when `s` is a type of vectors, static tuples
or variants: the lanes or the elements, or the one value that the variant
holds. -/
def builtFrom? (prog : Program) (s : Name) (fs : List (Name × Value)) : Option (List Value × Ty) := do
  guard (isVectorName s || isStaticTupleName s || isVariantName s)
  let sd ← findStruct prog s
  fs.findSome? fun
    | (f, .list es _) => if es.isEmpty then none else match sd.fields.lookup f with
      | some (.list u) | some (.array u _) => some (es.toList, u)
      | _ => none
    | _ => none

end MojoGrimoire.Comptime
