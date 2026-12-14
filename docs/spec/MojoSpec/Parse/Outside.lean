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

The specification says nothing of a program outside the subset: it neither
accepts nor rejects it, since Mojo may accept it. Every exclusion is
temporary, since the goal is a specification of the whole of Mojo. A
program outside the subset is reported with the line where the statement
that holds the first construct starts, and the text is read no further.

:::readable MojoGrimoire.Parse.Outside MojoGrimoire.Parse.ReadError MojoGrimoire.Parse.outsideString MojoGrimoire.Parse.outsideOutSelf MojoGrimoire.Parse.outsideRange MojoGrimoire.Parse.outsideFor MojoGrimoire.Parse.outsideShadow MojoGrimoire.Parse.outsideFunValue MojoGrimoire.Parse.outsideFnListInit MojoGrimoire.Parse.outsideOverload MojoGrimoire.Parse.outsideListMember MojoGrimoire.Parse.outsideArrayMember MojoGrimoire.Parse.outsideRaisingCall MojoGrimoire.Parse.shadowApplication MojoGrimoire.Parse.Outside.first
*Definition: constructs outside the subset.* A construct outside the
subset is reported with the line where the statement that holds it starts
and what it is: a string literal outside `print`, a call of `range`
outside a list construction or a `for` header, a `for` over any other
iterable, a type argument applied to a struct of the
program (`outsideShadow`), an unsupported use of a function as a value,
a list of functions built with constructor arguments (`outsideFnListInit`),
an overloaded function or method, a member of a list or of an array whose
types are not specified yet, a compile-time member of a value or a call
that may raise in a function that does not. A type argument applied to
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

MojoGrimoire.Parse.outsideRaisingCall 2663454787690747770

MojoGrimoire.Parse.ReadError 14870188863103296761

MojoGrimoire.Parse.outsideString 12462135805764742399

MojoGrimoire.Parse.outsideOutSelf 6757449440262919945

MojoGrimoire.Parse.outsideRange 294509395542865507

MojoGrimoire.Parse.outsideShadow 13463108893414005259

MojoGrimoire.Parse.outsideFunValue 12335089312055578591

MojoGrimoire.Parse.outsideOverload 5011035032053785565

MojoGrimoire.Parse.shadowApplication 996566480614136702

MojoGrimoire.Parse.Outside.first 17615288020677969667

MojoGrimoire.Parse.outsideFnListInit 17419434637530095998

MojoGrimoire.Parse.outsideFor 3642126134590406660
```
