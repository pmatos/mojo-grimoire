import VersoManual
import MojoGrimoire.Check.ElaborationTypeOperations
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field copies and last-use releases" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.wrapped_operation MojoGrimoire.Check.TypeCleanup.scheduled
An operation can end destructible storage before and after it runs. The result below covers non-binary expressions. For free or method calls it covers an empty before-call schedule. In a quiet state outside instantiation, it preserves the operation’s result type and all visible declarations.
:::

:::readable MojoGrimoire.Check.TypeCleanup.copy_fields
When a source copy of a named variable or a chain of named fields is accepted in one scope, its generated last-use destructions preserve the copy’s result type in any quiet extended scope outside instantiation. The copy’s last-use storage must be destructible there: the owned slots of the copied place that are not live after it, whether the copy or its enclosing statement releases them. Each may be an individual field. The operation includes the actual separation of parameter, local and temporary lifetimes.
:::

```pins
MojoGrimoire.Check.TypeCleanup.wrapped_operation 15714051903504662700

MojoGrimoire.Check.TypeCleanup.scheduled 13487758556667655093

MojoGrimoire.Check.TypeCleanup.copy_fields 14605455084838186822
```
