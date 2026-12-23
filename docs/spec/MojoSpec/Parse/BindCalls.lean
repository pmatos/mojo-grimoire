import VersoManual
import MojoGrimoire.Parse.BindCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.BindCalls` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Binding every call of a statement: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bindBinary
*Rule: operators.* An operator gives its operands by position, so a keyword-only
parameter of the method that it calls is not filled.
:::

:::readable MojoGrimoire.Parse.bindPlace MojoGrimoire.Parse.bindExpr MojoGrimoire.Parse.bindList MojoGrimoire.Parse.bindCalls MojoGrimoire.Parse.bindsIndex
*Rule: nested calls.* The calls within the arguments of a call bind before it
does, and those within a subscript before the subscript.
:::

```pins

MojoGrimoire.Parse.bindBinary 16431434603628863863

MojoGrimoire.Parse.bindPlace 2504218784981348193

MojoGrimoire.Parse.bindExpr 10995728516908124578

MojoGrimoire.Parse.bindList 106387392243689538

MojoGrimoire.Parse.bindCalls 10584459060873027930

MojoGrimoire.Parse.bindsIndex 7989490347005198210
```
