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

:::readable MojoGrimoire.Parse.Outside MojoGrimoire.Parse.ReadError MojoGrimoire.Parse.outsideOutSelf MojoGrimoire.Parse.outsideRange MojoGrimoire.Parse.outsideFor MojoGrimoire.Parse.outsideBinding MojoGrimoire.Parse.outsideShadow MojoGrimoire.Parse.outsideFunValue MojoGrimoire.Parse.outsideFnListInit MojoGrimoire.Parse.outsideOverload MojoGrimoire.Parse.outsideComptime MojoGrimoire.Parse.outsideValueCall MojoGrimoire.Parse.outsideListMember MojoGrimoire.Parse.outsideArrayMember MojoGrimoire.Parse.outsideStringMember MojoGrimoire.Parse.outsideLiteralMember MojoGrimoire.Parse.shadowApplication MojoGrimoire.Parse.Outside.first
*Definition: constructs outside the subset.* A construct excluded by
its form is reported with the line where the statement that holds it starts
and the kind of construct. It can be a private range count, a bare `__len__` on a range,
a reversal or overloaded type name, a range
member outside the subset, a `for` over anything other than a range,
a list, an array or a list iterator, a `for var` or `for ref` loop the subset does
not cover (`outsideBinding`), a type argument applied to a struct of the
program (`outsideShadow`), an unsupported use of a function as a value,
a list of functions built with constructor arguments (`outsideFnListInit`),
an overloaded function or method, a member of a list or of an array whose
types are not specified yet, a member of a String or of a string literal that is not specified
yet, a compile-time member of a value, a field or method of the result of a
call of a value (`outsideValueCall`), or code that runs at compile time
(`outsideComptime`). A type argument applied to
a name that the program declares as a struct, $`\mathsf{List}[\ldots]` or
$`\mathsf{Array}[\ldots, n]`, is outside the subset (`shadowApplication`),
at the line of the name: the struct takes no type arguments, so Mojo
rejects the application. The text of a file is no program of the subset
when it has a syntax error or such a construct. Of two constructs,
`Outside.first` keeps the one that comes first in the file, the first on a
line that holds both.
:::

```pins
MojoGrimoire.Parse.Outside 11459961351761570382

MojoGrimoire.Parse.outsideListMember 736028153322259318

MojoGrimoire.Parse.outsideArrayMember 16165854554840627418

MojoGrimoire.Parse.ReadError 14870188863103296761

MojoGrimoire.Parse.outsideOutSelf 6757449440262919945

MojoGrimoire.Parse.outsideRange 2935899728583993096

MojoGrimoire.Parse.outsideShadow 13463108893414005259

MojoGrimoire.Parse.outsideFunValue 12335089312055578591

MojoGrimoire.Parse.outsideOverload 5011035032053785565

MojoGrimoire.Parse.shadowApplication 788308793370046729

MojoGrimoire.Parse.Outside.first 17615288020677969667

MojoGrimoire.Parse.outsideFnListInit 17419434637530095998

MojoGrimoire.Parse.outsideFor 5691656119093828489

MojoGrimoire.Parse.outsideStringMember 9920917354204897769

MojoGrimoire.Parse.outsideLiteralMember 17920949533077242946

MojoGrimoire.Parse.outsideBinding 10287621868363390100

MojoGrimoire.Parse.outsideComptime 16070289844458430211

MojoGrimoire.Parse.outsideValueCall 14395500483395590212
```
