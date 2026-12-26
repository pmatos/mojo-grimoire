import VersoManual
import MojoGrimoire.Core.WrittenValue
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.WrittenValue` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Values where a name must stand: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.valueMark MojoGrimoire.Core.listedTypeMark MojoGrimoire.Core.spelledName MojoGrimoire.Core.spelled? MojoGrimoire.Core.spelledText MojoGrimoire.Core.knownInOrigin
*Definition: a value in the place of a name.* The origin of a reference and the list of traits
of a struct take names. An expression there is an error, whose class depends
on the names that the expression uses, so a declaration keeps these and the text.
A constant and a parameter in brackets are known names.
:::

:::readable MojoGrimoire.Core.operatorMark MojoGrimoire.Core.operatorEntry MojoGrimoire.Core.operatorEntry?
*Definition: an operator in a list of traits.* An entry with an operator, such as
`struct S(Copyable & Int)`, keeps its operands and operators too, in the order in which
they are read. The section on operators in a list of traits says what is wrong with it.
:::

```pins
MojoGrimoire.Core.valueMark 8377529030344148955

MojoGrimoire.Core.listedTypeMark 16987821871208245526

MojoGrimoire.Core.spelledName 14647483231560027136

MojoGrimoire.Core.spelled? 12324176725780254052

MojoGrimoire.Core.spelledText 14595573374665179683

MojoGrimoire.Core.knownInOrigin 621170061272242113

MojoGrimoire.Core.operatorMark 6224396553121839694

MojoGrimoire.Core.operatorEntry 17744738782436026265

MojoGrimoire.Core.operatorEntry? 1736218816480575774
```
