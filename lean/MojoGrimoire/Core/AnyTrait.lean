import MojoGrimoire.Core.Library

/-!
The parameters that take a value of any type with a trait (#2056): `Some[Writer]` and
`Some[Hasher]`. Each has a type of its own, of which a program knows only what the
trait promises.
-/

namespace MojoGrimoire.Core

/-- The name of the type of a parameter that takes any `Hasher` (#2056). -/
def anyHasherName : Name := "SomeHasher[]"

/-- The trait that a value must have to be passed `mut` to a parameter of the type
`t`, if that is one of any `Writer` or any `Hasher`: the parameter then names the
value itself, whatever its type is (#2056). -/
def openTrait? (t : Ty) : Option Name :=
  if t == .struct writerName then some "Writer" else if t == .struct anyHasherName then some "Hasher" else none

/-- Whether a parameter of the type `t` takes any writer or any hasher. -/
def opensAny (t : Ty) : Bool := (openTrait? t).isSome

end MojoGrimoire.Core
