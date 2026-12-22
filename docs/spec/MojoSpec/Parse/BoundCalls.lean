import VersoManual
import MojoGrimoire.Parse.BoundCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.BoundCalls` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The types of bound calls: readable blocks" =>

:::moduleDocs
:::

A bound call gives an argument for each parameter of the declaration that it
names, so its type is that declaration's result.

:::readable MojoGrimoire.Parse.sizeOf_args_pos
*Lemma.* A list of arguments has a positive size.
:::

:::readable MojoGrimoire.Parse.boundCall MojoGrimoire.Parse.boundMethod
*Rule: the type of a bound call.* Each argument has the type of its parameter
expected of it. The type arguments of a generic function or method are found
from the arguments in the order of the parameters, whatever the order of the
text.
:::

```pins

MojoGrimoire.Parse.sizeOf_args_pos 11221265774650543949

MojoGrimoire.Parse.boundCall 6841381949520493860

MojoGrimoire.Parse.boundMethod 11743733313781625114
```
