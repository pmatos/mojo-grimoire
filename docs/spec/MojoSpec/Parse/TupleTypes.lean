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
are.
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

:::readable MojoGrimoire.Parse.elementTy MojoGrimoire.Parse.Ty.withTuples MojoGrimoire.Parse.FnParams.withTuples MojoGrimoire.Parse.FunDecl.withTuples MojoGrimoire.Parse.namesTuples MojoGrimoire.Parse.appliedArguments
*Rule: a written type of tuples.* `Tuple[A, B]` names a type of tuples when
each argument is a type of the prelude or of the program. Among them are
other types of tuples and `None`, which stands here for the type of the
value `None`. A trait is no type of an element.
`Optional[T]` names a type of optional values in the same way.
:::

:::readable MojoGrimoire.Parse.programTuples MojoGrimoire.Parse.declareTuple MojoGrimoire.Parse.writtenTuples MojoGrimoire.Parse.inferTuples MojoGrimoire.Parse.tupleRounds
*Definition: the types of tuples of a program.* A program declares every
type of tuples that it writes and that its literals have, the types of the
elements before the type that holds them. The type of a literal can depend
on that of another, through a variable or the result of a function, so
the types are found in rounds until no new one appears. A program whose
literals need more than 64 rounds is outside this definition.
The types of optional values are declared with them, in the same rounds.
:::

```pins
MojoGrimoire.Parse.tupleDecl 17687857375809240856

MojoGrimoire.Parse.ordered 16435418126249678299

MojoGrimoire.Parse.tupleEquality 7085358466724609995

MojoGrimoire.Parse.tupleOrder 9615886870129493546

MojoGrimoire.Parse.tupleWriter 13609191442104421123

MojoGrimoire.Parse.elementTy 11966968524797059748

MojoGrimoire.Parse.Ty.withTuples 17867802690790867242

MojoGrimoire.Parse.FnParams.withTuples 6818358677995795171

MojoGrimoire.Parse.FunDecl.withTuples 11801892300891834010

MojoGrimoire.Parse.namesTuples 1317214513197846227

MojoGrimoire.Parse.appliedArguments 13413898722397975651

MojoGrimoire.Parse.programTuples 3260158167624253786

MojoGrimoire.Parse.declareTuple 400001836171023774

MojoGrimoire.Parse.writtenTuples 11715758475339219366

MojoGrimoire.Parse.inferTuples 3778317627834588082

MojoGrimoire.Parse.tupleRounds 343848799940353595

MojoGrimoire.Parse.tuplePart 5166647348705338942

MojoGrimoire.Parse.tupleComparison 6022496560313755542
```
