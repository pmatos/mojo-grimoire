import VersoManual
import MojoGrimoire.Elab.ThroughReferences
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operands read through a reference" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.isHiddenName MojoGrimoire.Elab.bindsRef MojoGrimoire.Elab.isRefVariable
*Definition: a `ref` variable.* The types of the variables also say which of them a
statement `ref x = …` declares, and what each may refer into. What a closure captured by reference is one of them in its body. Neither a parameter, whatever its convention, nor a variable
that no program names is one of them.
:::

:::readable MojoGrimoire.Elab.isTupleElement MojoGrimoire.Elab.givesReference MojoGrimoire.Elab.placeThrough MojoGrimoire.Elab.readThrough MojoGrimoire.Elab.capturesThrough
*Definition: read through a reference.* An operand is read through a reference when it
is a `ref` variable or a part of one, an element of a list, of an array or of a tuple, what a
pointer points to, or what a call returns by reference. A view that a call returns, such
as a slice, is a value. A closure that captures a `ref` variable by reference is made beside an operand that is read so.
:::

```pins
MojoGrimoire.Elab.capturesThrough 529637777788660567


MojoGrimoire.Elab.isHiddenName 7081065463687311649

MojoGrimoire.Elab.bindsRef 10917145393621431318

MojoGrimoire.Elab.isRefVariable 10844137329935968803

MojoGrimoire.Elab.isTupleElement 7645726893715308978

MojoGrimoire.Elab.givesReference 16896514730511461886

MojoGrimoire.Elab.placeThrough 99744977273845535

MojoGrimoire.Elab.readThrough 7632482829080386446
```
