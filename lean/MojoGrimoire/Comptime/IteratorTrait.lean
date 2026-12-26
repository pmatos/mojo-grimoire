import MojoGrimoire.Comptime.Match
import MojoGrimoire.Parse.Library

/-!
The traits `Iterator`, `Iterable` and `IterableOwned` in generic code (#2057, #1825).

A type parameter bounded by `Iterator` has a member `Element`, and a `__next__` that gives
one or raises `StopIteration`. So the trait is one like those of the program there, and its
declaration is a text of the library. A loop needs more: only an `Iterable` has an `__iter__`,
which gives an iterator of the type that its member `IteratorType` names
(`tests/sweep/associated-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The declarations of the traits of iterators, each after the trait that it names. The
members with parameters for an origin are read without these (`MojoGrimoire.Parse.withoutOrigins`). -/
def iteratorSources : List (Name × String) := [("Iterator", "
trait Iterator(Deinitable, Movable):
    comptime Element: AnyType
    def __next__(mut self) raises StopIteration -> Self.Element:
        ...
"), ("Iterable", "
trait Iterable:
    comptime IteratorType: Iterator
    def __iter__(ref self) -> Self.IteratorType:
        ...
"), ("IterableOwned", "
trait IterableOwned(Movable):
    comptime IteratorOwnedType: Iterator
    def __iter__(var self) -> Self.IteratorOwnedType:
        ...
")]

/-- The traits of `iteratorSources` that bound a type parameter of the program `p`, and `Iterator` with
each other one. -/
def boundIterators (p : Program) : List Name :=
  let bounds (k : Name) := !p.structs.any (·.name == k) && !p.constants.any (·.name == k) &&
    (p.generics.any (·.2.any (·.2.contains k)) || p.signatures.any (·.2.params.any (·.bounds.contains k)))
  let ks := (iteratorSources.map (·.1)).filter bounds
  if ks.isEmpty then [] else ("Iterator" :: ks).eraseDups

/-- Whether a trait of iterators of the library bounds a type parameter of the program `p`. -/
def boundsIterator (p : Program) : Bool := !(boundIterators p).isEmpty

/-- The expression `e` where a call `x.__iter__()` is the call `iter(x)`, which gives
the same iterator as a value of its own, as an argument has to be. -/
def asIter : Expr → Expr
  | .method p@(.var _) "__iter__" [] | .method p@(.field ..) "__iter__" [] => .call "iter" [.place p]
  | e => e

/-- The program `p` with the declarations of the traits of iterators that bound its type parameters
after its own, and with the iterators that its calls make as values (`asIter`). -/
def withIteratorTrait (p : Program) : Program :=
  if !boundsIterator p then p else
  let p := if builtinName p "iter" then mapFuns p (FunDecl.mapIn id asIter) else p
  let source := String.join (iteratorSources.filterMap fun (k, text) => if (boundIterators p).contains k then some text else none)
  match libraryText [] source with
  | some q => { p with
      structs := p.structs ++ q.structs, constants := p.constants ++ q.constants
      signatures := p.signatures ++ q.signatures, markers := p.markers ++ q.markers }
  | none => p

end MojoGrimoire.Comptime
