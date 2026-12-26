import VersoManual
import MojoGrimoire.Parse.ViewCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of a view that other operations give" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.viewMethodCall
*Rule: methods that are other operations.* For a view $`s` of elements:

- `s.__reversed__()` is `reversed(s)`.
- `s.as_imm()` is the same view, which only reads its elements.
- `s.unsafe_subspan(offset=a, length=n)` is `s[a:][:n]`. Both arguments need their names, and are
  `Int`s.
- `s.binary_search_by(f)` is a search that asks $`f`
  (`MojoGrimoire.Parse.searchSource`). $`f` borrows an element, gives an `Int` and does not raise. It is
  a function by its name, or a closure. Anything else is `typeMismatch`, a variable that
  holds a function included.
:::

```pins
MojoGrimoire.Parse.TyEnv.viewMethodCall 6077802570425633404
```
