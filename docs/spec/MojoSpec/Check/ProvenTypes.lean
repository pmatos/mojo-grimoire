import VersoManual
import MojoGrimoire.Check.ProvenTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a signature proves of its types" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.unfitArgument MojoGrimoire.Check.argumentNeeds
*Table: what the types of the library ask of their arguments.* The keys of a `Dict` and of a `Counter` and the elements of a
`Set` can be compared and hashed, and those of a `BinaryHeap` have an order. Keys, and the values of a `Dict`, `Set`, `Deque` and
`LinkedList` can be moved. The keys of a `Counter` and the elements of a `BinaryHeap` can also be copied and destroyed.
:::

:::readable MojoGrimoire.Check.argumentTexts MojoGrimoire.Check.unprovenName? MojoGrimoire.Check.unprovenType? MojoGrimoire.Check.unprovenParams?
*Definition: a type that asks more than is known.* An argument that is a type parameter must have what is asked by its bounds
or by the `where` of the function. This holds for a type inside of another one too, as in `List[Dict[Int, T]]` and
`def(Dict[Int, T]) thin -> None`.
:::

:::readable MojoGrimoire.Check.provenTypes MojoGrimoire.Check.onlyUnproven
*Rule: a signature proves its types.* In
```
def f[T: AnyType](d: Dict[Int, T]):
    pass
```
nothing says that a `T` can be moved, which is `unprovenConstraint`. Every other error of the signature comes first: a name
that is unknown in a later parameter, a repeated name or a wrong `deinit`. With `[T: Movable]`, or with
`where conforms_to(T, Movable)`, it is accepted. The same holds of a method and of an initializer.
:::

```pins
MojoGrimoire.Check.unfitArgument 4469546088998917144

MojoGrimoire.Check.argumentNeeds 13706853527623251830

MojoGrimoire.Check.argumentTexts 14625436389305325653

MojoGrimoire.Check.unprovenName? 5004550473022509789

MojoGrimoire.Check.unprovenType? 7195008374963942716

MojoGrimoire.Check.unprovenParams? 2004449514810327555

MojoGrimoire.Check.provenTypes 14221415037618742358

MojoGrimoire.Check.onlyUnproven 8226620292354289225
```
