import VersoManual
import MojoGrimoire.Parse.StoredFirst
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.StoredFirst` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The value of an assignment to a subscript: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.storedFirst?
*Rule: two conversions.* In `s[i, j] = v`, `v` is converted to the type that
`s[i, j]` has when it is read, and the result to the type of the last parameter of the
setter. So where the getter gives an `Int` and the setter takes a `C`, to which an `Int`
converts, `s[i, j] = 1` makes one `C`, and `s[i, j] = C(1)` is an error. A `v`
that does not convert to the first type is an error, even when the setter takes its type.
:::

:::readable MojoGrimoire.Parse.storesCall MojoGrimoire.Parse.storesParts? MojoGrimoire.Parse.storesAlone
*Definition: the parts of such an assignment.* It holds the value with the type of the
getter, the place, the indices and the name of the setter's last parameter. The indices
are evaluated first, then the value takes the type, and then the setter is chosen.
:::

```pins
MojoGrimoire.Parse.storedFirst? 1249189066404088773

MojoGrimoire.Parse.storesCall 15125678533758753781

MojoGrimoire.Parse.storesParts? 12062799603844916505

MojoGrimoire.Parse.storesAlone 2968104626345359920
```
