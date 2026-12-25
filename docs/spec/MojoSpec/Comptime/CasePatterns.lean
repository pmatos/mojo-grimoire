import VersoManual
import MojoGrimoire.Comptime.CasePatterns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Patterns for the cases of a type with parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.casesNamed? MojoGrimoire.Comptime.casePattern?
*Rule: a pattern that names its type.* `case B[Int].full(x)`, `case B.full(x)`
and in a method of the type `case Self.full(x)` name the same case. The
arguments in brackets are not compared with those of the subject. `Optional.some(x)`
and `Optional.none` are cases of any `Optional`.
:::

```pins
MojoGrimoire.Comptime.casesNamed? 13629302483448273456

MojoGrimoire.Comptime.casePattern? 12167205933051664781
```
