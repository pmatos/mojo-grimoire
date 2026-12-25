import VersoManual
import MojoGrimoire.Check.WrittenOrigins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What is no origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.namesNoPlace MojoGrimoire.Check.noOriginError
*Rule: what is no origin.* A type, a literal or a function has no origin. Written where an origin is expected, as in
`Pointer[Int, Int]` or `V[3](p)`, it is `typeMismatch`. As an argument of `origin_of`, which takes places, it is
`escapingReference`: `origin_of(3)`. A name that nothing in scope has is `unknownVariable` in both.
:::

:::readable MojoGrimoire.Check.subscripted MojoGrimoire.Check.indexError MojoGrimoire.Check.indexPathType MojoGrimoire.Check.countedElem MojoGrimoire.Check.subscriptError
*Rule: the index in an origin.* The origin of `xs[i + 1]` is that of every element of `xs`, whichever number the index
gives. The index never runs, so `origin_of(d["none"])` is valid for a dictionary without that key. But its names and
its types count, as those of the argument of `__getitem__` do:

- A list, an array and a view need a number. A dictionary needs a key, and a struct of the program what its method
  takes. A variable, a field, an element, a literal and the result of a function of the program must each have that
  type, but a literal number fits any type of number. Otherwise the error is `noMatchingMethod` for a list, an array and a
  view, and `typeMismatch` for the others.
- An argument of a call may have any type, as in `origin_of(xs[len(ys)])`.
- A name that nothing in scope has is `unknownVariable`, also in an argument, and a missing field is `unknownAttribute`.

The method has to return a reference, whose origin is then the one written: `origin_of(d[k])` is that of every value of
the dictionary `d`. One that returns a value is `escapingReference`, as is a subscript of a number. A type without the
method is `notAList`.
:::

```pins

MojoGrimoire.Check.namesNoPlace 15903649225318924030

MojoGrimoire.Check.noOriginError 11399725429777234026

MojoGrimoire.Check.indexError 8217188727213467576

MojoGrimoire.Check.indexPathType 2739031823021734439

MojoGrimoire.Check.countedElem 11235468636208158383

MojoGrimoire.Check.subscripted 10526588236525553085

MojoGrimoire.Check.subscriptError 14051199409189404858
```
