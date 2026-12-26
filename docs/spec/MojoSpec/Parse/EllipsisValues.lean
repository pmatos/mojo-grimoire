import VersoManual
import MojoGrimoire.Parse.EllipsisValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.EllipsisValues` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The value ...: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ellipsisType MojoGrimoire.Parse.ellipsisSource
*Rule: `...` is a value of its own type.* A variable can hold it, a list and a tuple
too, and it is copied implicitly and passed to a generic function. The type has no name, no
members and no operators, and no other type takes its value:

```
def main():
    var x = ...
    var y = [x, ...]
    print(len(y))
```

This prints `2`. `print(...)` is `notPrintable`, `... == ...` is `missingMethod`,
`x.f()` is `unknownAttribute`, and `var n: Int = ...` is `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.ellipsisIsValue MojoGrimoire.Parse.ellipsisCalls MojoGrimoire.Parse.withEllipsisValues MojoGrimoire.Parse.hasEllipsisValue
*Definition: where `...` is a value.* At the start of a statement `...` is the statement
that does nothing. In the brackets after a name, as in `List[...]`, it leaves the
parameters of a type open. Between the dots of an import it is three of them. Anywhere
else it is a value: after `=`, `return` or an operator, in parentheses, in braces, and in the
brackets of a list.
:::

```pins
MojoGrimoire.Parse.ellipsisType 3112137109725161109

MojoGrimoire.Parse.ellipsisSource 14716504739975774301

MojoGrimoire.Parse.ellipsisIsValue 3955611608956927142

MojoGrimoire.Parse.ellipsisCalls 1004608091483377452

MojoGrimoire.Parse.withEllipsisValues 4102917397023197717

MojoGrimoire.Parse.hasEllipsisValue 12810278953808581811
```
