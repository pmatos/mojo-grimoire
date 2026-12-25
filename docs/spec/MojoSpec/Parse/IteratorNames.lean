import VersoManual
import MojoGrimoire.Parse.IteratorNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of iterators in a loop" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.iteratorFunctions MojoGrimoire.Parse.iteratorCallee MojoGrimoire.Parse.iteratorCallee? MojoGrimoire.Parse.iteratorTy MojoGrimoire.Parse.iteratorElement?
*Definition: iterators of iterables.* `enumerate`, `zip`, `map` and `filter`
make an iterator from others, as those of `std.itertools` do, and `reversed`
makes one from a list, an array, a range or a dictionary. Such an iterator either owns what it walks or only reads it, and
it has a type for its elements.
:::

:::readable MojoGrimoire.Parse.keptArgument MojoGrimoire.Parse.givenArgument MojoGrimoire.Parse.reversedArgument MojoGrimoire.Parse.reversingMethod MojoGrimoire.Parse.typedArgument
*Definition: what an iterator does with its argument.* An owned list or array
that is only read is kept until the loop ends. A place that is to be owned
is taken by the iterator. `reversed` keeps a list or an array that no place
holds in the same way, and walks it by reference. `reversed` of a view walks
what the view shows, and keeps nothing.
:::

```pins

MojoGrimoire.Parse.iteratorFunctions 4355069358586481974

MojoGrimoire.Parse.iteratorCallee 6257681306445826005

MojoGrimoire.Parse.iteratorCallee? 11808544578236486536

MojoGrimoire.Parse.iteratorTy 17651689534325310771

MojoGrimoire.Parse.iteratorElement? 15571342252330296964

MojoGrimoire.Parse.keptArgument 16501998850036644516

MojoGrimoire.Parse.givenArgument 673396548863436299

MojoGrimoire.Parse.reversedArgument 13758563501732870234

MojoGrimoire.Parse.reversingMethod 903202648463551642

MojoGrimoire.Parse.typedArgument 11543560207119734629
```
