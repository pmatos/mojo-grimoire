import VersoManual
import MojoGrimoire.Check.MethodReference
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.MethodReference`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Methods named without a call: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.methodReference MojoGrimoire.Check.referencedMethod? MojoGrimoire.Check.referenceError?
*Rule: a method named without a call.* `v.m` is no value where `m` is a method of
`v`. It is an `unsupportedBoundMethod`, or an `ambiguousCall` if several methods of `v`
have that name. The signature of the method is read first, so an error in it, such as
the name of a type that nothing declares, comes before this one.
:::

```pins
MojoGrimoire.Check.methodReference 16947366906518624332

MojoGrimoire.Check.referencedMethod? 16766756090560302830

MojoGrimoire.Check.referenceError? 13720597533572281166
```
