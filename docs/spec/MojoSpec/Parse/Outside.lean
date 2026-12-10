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

:::moduleDocs (fingerprint := "3819502854974679738")
:::

An excluded construct, and why a text is no program of the subset.

The specification says nothing of a program outside the subset: it neither
accepts nor rejects it, since Mojo may accept it. Every exclusion is
temporary, since the goal is a specification of the whole of Mojo. A
program outside the subset is reported with the line where the statement
that holds the first construct starts, and the text is read no further.

:::readable MojoGrimoire.Parse.Outside MojoGrimoire.Parse.ReadError MojoGrimoire.Parse.outsideString MojoGrimoire.Parse.outsideOutSelf MojoGrimoire.Parse.outsideRange MojoGrimoire.Parse.outsideLoopExit MojoGrimoire.Parse.outsideShadow MojoGrimoire.Parse.outsideFunValue MojoGrimoire.Parse.outsideOverload MojoGrimoire.Parse.shadowApplication MojoGrimoire.Parse.Outside.first (fingerprint := "17009945951059035618")
*Definition: constructs outside the subset.* A construct outside the
subset is reported with the line where the statement that holds it starts
and what it is: a string literal outside `print`, a call of `range`
outside $`\mathsf{List}[T](\ldots)`, a $`\mathsf{break}` or
$`\mathsf{continue}` statement, a type argument applied to a struct of the
program (`outsideShadow`), a function of the program used as a value, or
an overloaded function or method. A type argument applied to a name that
the program declares as a struct, $`\mathsf{List}[\ldots]` or
$`\mathsf{Array}[\ldots, n]`, is outside the subset (`shadowApplication`),
at the line of the name: the struct takes no type arguments, so Mojo
rejects the application. The text of a file is no program of the subset
when it has a syntax error or such a construct. Of two constructs,
`Outside.first` keeps the one that comes first in the file, the first on a
line that holds both.
:::
