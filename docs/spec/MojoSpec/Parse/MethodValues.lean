import VersoManual
import MojoGrimoire.Parse.MethodValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.MethodValues`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Methods by their names: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.givenCopy MojoGrimoire.Parse.methodValueName MojoGrimoire.Parse.methodValue MojoGrimoire.Parse.methodValueDecl? MojoGrimoire.Parse.methodNamed
*Rule: a method as a value.* `S.m` without a call is the method `m` of the
struct `S` as a function value. Its first parameter is the receiver, passed as
`self` is, and a `deinit self` as a `var` parameter. So `xs^.deinit_with(S.close)`
closes every element of `xs`. A name with several declarations, and a method that
returns a reference, have no such value yet. A variable named `S` hides the struct. The method `copy`
that every copyable struct has is such a value too, `S.copy`, when the struct declares none.
:::

:::readable MojoGrimoire.Parse.withDestructor MojoGrimoire.Parse.withDestructors
*Rule: a destructor by its name.* `x^.__deinit__()` and `S.__deinit__(x^)`
destroy $`x` as the end of its life does. Every struct that is `Deinitable`, or
that declares a destructor, has this method.
:::

:::readable MojoGrimoire.Parse.methodCaller
*Rule: a method as a function.* `S.m` takes the receiver first, with the convention of `self`, and then the
arguments of `m`, those after `*` by their names. What its result borrows from `self` it borrows from that first argument.
:::

```pins
MojoGrimoire.Parse.givenCopy 14669314337608506277

MojoGrimoire.Parse.methodValueName 12722560557622901464

MojoGrimoire.Parse.methodValue 11730439982878184690

MojoGrimoire.Parse.methodValueDecl? 18049004255342481701

MojoGrimoire.Parse.methodNamed 5981555038864007040

MojoGrimoire.Parse.withDestructor 11350683208442676520

MojoGrimoire.Parse.withDestructors 4480785776947849403

MojoGrimoire.Parse.methodCaller 7182348469341191759
```
