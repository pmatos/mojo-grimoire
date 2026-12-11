import VersoManual
import MojoGrimoire.Soundness.InitializerAtom
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar values in an initializer" =>

:::moduleDocs
:::

An initializer can use a parameter to fill one field while other fields of `self` are still blank.

:::readable MojoGrimoire.Soundness.InitializerAtom
The scalar expressions here are integer literals, Boolean literals and names of scalar parameters. A parameter has its declared type.
:::

:::readable MojoGrimoire.Soundness.InitializerAtom.value MojoGrimoire.Soundness.InitializerAtom.operand
Suppose the parameters are bound to whole values of their types and their names are distinct from one another and from `self`. Evaluating one of these expressions as a value gives a whole value of its type. As an operand, a literal supplies a value directly and a parameter supplies a location. Loading that operand gives a whole value of the same type. Each step leaves the machine unchanged on success and may stop for lack of fuel or stack space.
:::

```pins
MojoGrimoire.Soundness.InitializerAtom 5493764667996357524

MojoGrimoire.Soundness.InitializerAtom.value 10775109909262161793

MojoGrimoire.Soundness.InitializerAtom.operand 8860916613829531522
```
