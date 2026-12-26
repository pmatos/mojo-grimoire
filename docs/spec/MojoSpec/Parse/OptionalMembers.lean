import VersoManual
import MojoGrimoire.Parse.OptionalMembers
import MojoSpecSite.ReadableElab

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.OptionalMembers` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Optional values made of optional values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.optionalCall?
*Rule: `map`.* `o.map(f)` is an optional value that holds `f(x)` when $`o` holds $`x`, and an empty one otherwise.
It takes $`o` as `reverse` takes a tuple, and `f` gets the value itself. `f` is a function of
one argument, which has the type that $`o` holds, and raises nothing. Any other argument is a `typeMismatch`:

```
var o: Optional[Int] = 3
print(o.map(double))  # 6
```
:::

```pins
MojoGrimoire.Parse.optionalCall? 7068335072193656747
```
