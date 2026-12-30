import MojoGrimoire.Parse.DescriptorSource
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Core.Optional

/-!
The optional values of a type that has a value for "none" (#2509). An `Optional[RawFileDescriptor]`
needs no flag, since -1 is the number of no file: made of that number, it holds nothing.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The program `prog` in which an optional value made of a number is empty where the number is -1. Only a
program that may have such a number has the function that asks (`nicheSource`). -/
def withNiches (prog : Program) : Program :=
  if !prog.funs.any (·.name == "$heldDescriptors") then prog else
  mapFuns prog <| FunDecl.mapIn id fun
    | .call f [.list (.list (.struct "RawFileDescriptor")) [e]] =>
      .call f [if isOptionalName f then .call "$heldDescriptors" [e] else .list (.list (.struct "RawFileDescriptor")) [e]]
    | e => e

end MojoGrimoire.Parse
