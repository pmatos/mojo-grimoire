import MojoGrimoire.Comptime.Match
import MojoGrimoire.Parse.Library

/-!
The trait `Iterator` in generic code (#2057).

A type parameter bounded by `Iterator` has a member `Element`, and a `__next__` that gives
one or raises `StopIteration`. So the trait is one like those of the program there, and its
declaration is a text of the library. A loop needs more: only an `Iterable` has an `__iter__`
(`tests/sweep/associated-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The declaration of the trait `Iterator`. -/
def iteratorSource : String := "
trait Iterator(Deinitable, Movable):
    comptime Element: AnyType
    def __next__(mut self) raises StopIteration -> Self.Element:
        ...
"

/-- Whether a type parameter of the program `p` is bounded by the `Iterator` of the library. -/
def boundsIterator (p : Program) : Bool :=
  !p.structs.any (·.name == "Iterator") && !p.constants.any (·.name == "Iterator") &&
    (p.generics.any (·.2.any (·.2.contains "Iterator")) || p.signatures.any (·.2.params.any (·.bounds.contains "Iterator")))

/-- The program `p` with the declaration of `Iterator` after its own, if a type parameter
has that bound. -/
def withIteratorTrait (p : Program) : Program :=
  if !boundsIterator p then p else
  match libraryText [] iteratorSource with
  | some q => { p with
      structs := p.structs ++ q.structs, constants := p.constants ++ q.constants
      signatures := p.signatures ++ q.signatures, markers := p.markers ++ q.markers }
  | none => p

end MojoGrimoire.Comptime
