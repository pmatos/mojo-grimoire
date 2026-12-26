import MojoGrimoire.Check.HeldTypes
import MojoGrimoire.Check.PointerConvert
import MojoGrimoire.Parse.Generics

/-!
The origins in the types of the library's functions (#1822).

`swap(p, q)` for two pointers calls the library's function for their type, which names a variable of the caller:
`Pointer[Int, origin_of(x)]`. The function cannot name `x`. So it has an origin parameter in the place of each origin, as the copy
of a program's own function for such a type has (`MojoGrimoire.Comptime.closedParams`).
The code of a closure cannot name the places that a captured pointer leads to either, and has such parameters too.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type `t` in the code of a closure, with an origin parameter, named after `x`, in the place of each of the origins `os`. A
pointer still does what it may do by its type. -/
def withParameters (x : Name) (os : List HeldOrigin) (t : Ty) : Ty :=
  mapOrigins (fun k o => (k, ((os.idxOf? (k, o)).map fun i => .parts [⟨openRoot s!"{x}.origin{i}", []⟩]).getD o)) t

/-- The library's function `fd` for the types `ts`, with an origin parameter in the place of each origin that they name. The
arguments decide whether what it leads to may change. -/
def FunDecl.closedOrigins (ts : List Ty) (fd : FunDecl) : FunDecl :=
  let os := (ts.flatMap originsIn).eraseDups
  if os.isEmpty then fd else
  FunDecl.mapIn (mapOrigins fun k o => ((os.idxOf? (k, o)).map fun i => broughtOrigin s!"T.origin{i}").getD (k, o)) id fd

end MojoGrimoire.Parse
