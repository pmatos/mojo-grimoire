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

:::readable MojoGrimoire.Parse.Outside MojoGrimoire.Parse.ReadError MojoGrimoire.Parse.outsideString MojoGrimoire.Parse.outsideOutSelf MojoGrimoire.Parse.outsideRange MojoGrimoire.Parse.outsideRangeIndex MojoGrimoire.Parse.outsideFor MojoGrimoire.Parse.outsideShadow MojoGrimoire.Parse.outsideFunValue MojoGrimoire.Parse.outsideFnListInit MojoGrimoire.Parse.outsideOverload MojoGrimoire.Parse.outsideListMember MojoGrimoire.Parse.outsideArrayMember MojoGrimoire.Parse.shadowApplication MojoGrimoire.Parse.Outside.first
*Definition: constructs outside the subset.* A construct outside the
subset is reported with the line where the statement that holds it starts
and what it is: a string literal outside a message or `print`, a range subscript,
length, reversal or overloaded type name, a field write or reference on a range
without an explicit step, a call of `iter` or `next` on a range,
a range member outside the subset, a `for` over another iterable,
a type argument applied to a struct of the
program (`outsideShadow`), an unsupported use of a function as a value,
a list of functions built with constructor arguments (`outsideFnListInit`),
an overloaded function or method, a member of a list or of an array whose
types are not specified yet or a compile-time member of a value. A type argument applied to
a name that the program declares as a struct, $`\mathsf{List}[\ldots]` or
$`\mathsf{Array}[\ldots, n]`, is outside the subset (`shadowApplication`),
at the line of the name: the struct takes no type arguments, so Mojo
rejects the application. The text of a file is no program of the subset
when it has a syntax error or such a construct. Of two constructs,
`Outside.first` keeps the one that comes first in the file, the first on a
line that holds both.
:::

```pins
MojoGrimoire.Parse.outsideRangeIndex 704776308488610309

MojoGrimoire.Parse.Outside 11459961351761570382

MojoGrimoire.Parse.outsideListMember 736028153322259318

MojoGrimoire.Parse.outsideArrayMember 16165854554840627418

MojoGrimoire.Parse.ReadError 14870188863103296761

MojoGrimoire.Parse.outsideString 12462135805764742399

MojoGrimoire.Parse.outsideOutSelf 6757449440262919945

MojoGrimoire.Parse.outsideRange 2935899728583993096

MojoGrimoire.Parse.outsideShadow 13463108893414005259

MojoGrimoire.Parse.outsideFunValue 12335089312055578591

MojoGrimoire.Parse.outsideOverload 5011035032053785565

MojoGrimoire.Parse.shadowApplication 8761489557973107771

MojoGrimoire.Parse.Outside.first 17615288020677969667

MojoGrimoire.Parse.outsideFnListInit 17419434637530095998

MojoGrimoire.Parse.outsideFor 3642126134590406660
```
