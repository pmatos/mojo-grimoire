import VersoManual
import MojoGrimoire.Parse.TupleTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations of tuple types" =>

:::moduleDocs
:::

What a type of tuples declares follows from the types of its elements.

:::readable MojoGrimoire.Parse.tupleDecl MojoGrimoire.Parse.ordered
*Definition: the members of a type of tuples.* A tuple has a field for each
element, made in order. Its values are copied implicitly when those of
every element are, and only by `.copy()` when some element is copied only
so. One element that cannot be copied leaves the tuple without copies. A
tuple can always be moved. `__len__` gives the number of elements. A tuple
is written, compared for equality, ordered and hashed when all of its elements
are. It has a default value, and is passed in registers, when all of them have one or are so.
:::

:::readable MojoGrimoire.Parse.tuplePart MojoGrimoire.Parse.tupleComparison MojoGrimoire.Parse.tupleEquality MojoGrimoire.Parse.tupleOrder
*Rule: comparisons of tuples.* `==` and `!=` compare the elements in order
and stop at the first pair that differs. `<`, `<=`, `>` and `>=` are
lexicographic: the first pair of elements that differ decides, and tuples
without one are equal. Both tuples have the same type.
:::

:::readable MojoGrimoire.Parse.tupleWriter
*Rule: the text of a tuple.* A tuple is written as its elements between
parentheses, separated by a comma and a space. A tuple of one element has a
comma after it, `(7,)`, and the empty tuple is `()`.
:::

:::readable MojoGrimoire.Parse.undeclaredIn MojoGrimoire.Parse.elementTy MojoGrimoire.Parse.Ty.withTuples MojoGrimoire.Parse.FnParams.withTuples MojoGrimoire.Parse.staticCall MojoGrimoire.Parse.FunDecl.withTuples MojoGrimoire.Parse.namesTuples MojoGrimoire.Parse.appliedArguments
*Rule: a written type of tuples.* `Tuple[A, B]` names a type of tuples when
each argument is a type of the prelude or of the program. Among them are
other types of tuples and `None`, which stands here for the type of the
value `None`. A trait is no type of an element. A pointer whose origin is
`MutUntrackedOrigin`, `ImmUntrackedOrigin` or `ImmStaticOrigin` may be one, and so may a pointer
or a view with an origin of places (`tupleOf`).
`Optional[T]` names a type of optional values in the same way. Either may be
the type of the elements of a list, an array or a view. `Dict[K, V]` names
one of dictionaries, `Set[K]` one of sets, and `Variant[A, B]` one of variants. `StaticTuple[T, 3]` and `IndexList[3]` name one of static
tuples, whose elements `staticElement` allows. `Counter[K]`, `Deque[T]`, `LinkedList[T]`, `BinaryHeap[T]` and
`BitSet[n]` name types of the other collections. The elements of a heap must be `ordered`. A $`K` that cannot be the type
of a key (`keyTy`) is a `typeMismatch` wherever the type is written.
Once the type before it has its name, `Atomic[T].m(…)` is a call of a method of that type.
:::

:::readable MojoGrimoire.Parse.programTuples MojoGrimoire.Parse.declareTuple MojoGrimoire.Parse.writtenTuples
*Definition: the types of tuples of a program.* A program declares every
type of tuples that it writes and that its literals have, the types of the
elements before the type that holds them. The section on the declarations
that a body needs says how the literals' types are found.
The types of optional values are declared with them, in the same rounds, and
so are those of vectors, and `Slice`, after the type of its parts. The call `Array[T, n]()` declares the type of
its elements.
:::

```pins
MojoGrimoire.Parse.tupleDecl 17943181060726336117

MojoGrimoire.Parse.ordered 5909451493399574037

MojoGrimoire.Parse.tupleEquality 14746945021260389601

MojoGrimoire.Parse.tupleOrder 4713019183683452646

MojoGrimoire.Parse.tupleWriter 11406839435390941008

MojoGrimoire.Parse.elementTy 10918267772702486850

MojoGrimoire.Parse.Ty.withTuples 3529979161229020442

MojoGrimoire.Parse.FnParams.withTuples 4713355159486892981

MojoGrimoire.Parse.FunDecl.withTuples 8352642326874072036

MojoGrimoire.Parse.namesTuples 9217875235653978446

MojoGrimoire.Parse.appliedArguments 16100233940435319173

MojoGrimoire.Parse.programTuples 17675328373890919509

MojoGrimoire.Parse.declareTuple 14098350418798149551

MojoGrimoire.Parse.writtenTuples 16442205302628422366

MojoGrimoire.Parse.tuplePart 3580742161669009174

MojoGrimoire.Parse.tupleComparison 7362675288113613462

MojoGrimoire.Parse.staticCall 16161573606102691999

MojoGrimoire.Parse.undeclaredIn 15711901627822426281
```
