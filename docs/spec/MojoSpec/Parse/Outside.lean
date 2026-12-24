import VersoManual
import MojoGrimoire.Parse.Outside
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Outside`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Excluded constructs: readable blocks" =>

:::moduleDocs
:::

An excluded construct, and why a text is no program of the subset.

An exclusion leaves the behavior unspecified. Every exclusion is
temporary, since the goal is a specification of the whole of Mojo.
An exclusion known before execution is reported at the line where
the statement containing the first such construct starts. A limit
found only during execution has no line number and leaves earlier
output intact.

:::readable MojoGrimoire.Parse.Outside MojoGrimoire.Parse.ReadError MojoGrimoire.Parse.outsideOutSelf MojoGrimoire.Parse.outsideNested MojoGrimoire.Parse.outsideRange MojoGrimoire.Parse.outsideFor MojoGrimoire.Parse.outsideBinding MojoGrimoire.Parse.outsideShadow MojoGrimoire.Parse.outsideFunValue MojoGrimoire.Parse.outsideFnListInit MojoGrimoire.Parse.outsideOverload MojoGrimoire.Parse.outsideValueCall MojoGrimoire.Parse.outsideListMember MojoGrimoire.Parse.outsideArrayMember MojoGrimoire.Parse.outsideStringMember MojoGrimoire.Parse.outsideLiteralMember MojoGrimoire.Parse.shadowApplication MojoGrimoire.Parse.Outside.first MojoGrimoire.Parse.outsideRest MojoGrimoire.Parse.outsideCases
*Definition: constructs outside the subset.* A construct excluded by
its form is reported with the line where the statement that holds it starts
and the kind of construct. It can be a function inside a function, a `lambda`, a function type
that is not `thin` (`outsideNested`), a private range count, a bare `__len__` on a range,
a reversal or overloaded type name, a range
member outside the subset, a `for` over anything other than a range,
a list, an array, a view or a list iterator, a `for var` or `for ref` loop the subset does
not cover (`outsideBinding`), a type argument applied to a struct of the
program (`outsideShadow`), an unsupported use of a function as a value,
a list of functions built with constructor arguments (`outsideFnListInit`),
an overloaded function or method, a member of a list or of an array whose
types are not specified yet, a member of a String or of a string literal that is not specified
yet, a compile-time member of a value, or a field or method of the result of a
call of a value (`outsideValueCall`), a pattern after the `*` of a list pattern
that is no name, a `comptime match`, or a type with cases that has parameters. A type argument applied to
a name that the program declares as a struct, $`\mathsf{List}[\ldots]` or
$`\mathsf{Array}[\ldots, n]`, is outside the subset (`shadowApplication`),
at the line of the name: the struct takes no type arguments, so Mojo
rejects the application. The text of a file is no program of the subset
when it has a syntax error or such a construct, or when its compile-time
code has an error, which is found while that code is replaced. Of two constructs,
`Outside.first` keeps the one that comes first in the file, the first on a
line that holds both.
:::

:::readable MojoGrimoire.Parse.thinFollows MojoGrimoire.Parse.isThin MojoGrimoire.Parse.nestedLine
*Rule: functions inside functions.* A `def` that stands in the block of a
function, or deeper in the block of a struct than its methods do, is a function
inside a function. It puts the program outside the subset wherever it stands,
as do a `lambda` and a function type without `thin`, which may stand before or
after its other effects, `raises` and `abi("C")`. A word after `.` or `def`
is a name, so a method may be named `lambda`.
:::

```pins
MojoGrimoire.Parse.thinFollows 8121384863584726275

MojoGrimoire.Parse.Outside 11459961351761570382

MojoGrimoire.Parse.outsideListMember 5954994708783797562

MojoGrimoire.Parse.outsideArrayMember 15594161646418006343

MojoGrimoire.Parse.ReadError 1850427191055935617

MojoGrimoire.Parse.outsideOutSelf 704553898655704254

MojoGrimoire.Parse.outsideRange 4030166704925271180

MojoGrimoire.Parse.outsideShadow 16110696893179396695

MojoGrimoire.Parse.outsideFunValue 17424807065251365185

MojoGrimoire.Parse.outsideOverload 17630947386767281919

MojoGrimoire.Parse.shadowApplication 14171795658580987421

MojoGrimoire.Parse.Outside.first 7009154487788037521

MojoGrimoire.Parse.outsideFnListInit 5312157785749361821

MojoGrimoire.Parse.outsideFor 13923718055725877888

MojoGrimoire.Parse.outsideStringMember 3993939839470259694

MojoGrimoire.Parse.outsideLiteralMember 6861595464121548945

MojoGrimoire.Parse.outsideBinding 14969819853443873045

MojoGrimoire.Parse.outsideValueCall 8401396810017132692

MojoGrimoire.Parse.outsideNested 15902236428740649290

MojoGrimoire.Parse.isThin 12527225895785108232

MojoGrimoire.Parse.nestedLine 9506652066522039534

MojoGrimoire.Parse.outsideRest 1779817625416678723

MojoGrimoire.Parse.outsideCases 3439420556053804176
```
