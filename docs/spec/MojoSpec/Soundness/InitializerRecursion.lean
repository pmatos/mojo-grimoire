import VersoManual
import MojoGrimoire.Soundness.InitializerRecursion
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Returning a recursive construction" =>

:::moduleDocs
:::

Under the preceding argument rules, an initializer for `Box` may return `Box(self.m)` or `Box(n + 1)`. In both cases the new construction has its own receiver. The difference is when the old receiver can be cleared.

:::readable MojoGrimoire.Soundness.InitializerValue.blank MojoGrimoire.Soundness.InitializerFields.blank
Clearing a struct preserves the slots of its fields, including those of nested structs. A struct with no fields becomes a single uninitialized slot.
:::

:::readable MojoGrimoire.Soundness.ReceiverFrame.recursiveReplacement
In `Box(self.m)`, the old receiver must still supply an initialized field when the argument is evaluated. In `Box(n + 1)`, the old receiver may already have been cleared. The argument can still use the parameter `n`. In either case borrowed arguments keep their original locations, even if the same borrow appears more than once. In either order the recursive construction runs with less fuel. If successful, it supplies a whole replacement and can change only ordinary scalar parameters among the enclosing initializer’s existing cells.
:::

```pins
MojoGrimoire.Soundness.InitializerValue.blank 6259993018584509831

MojoGrimoire.Soundness.InitializerFields.blank 3362458952452939739

MojoGrimoire.Soundness.ReceiverFrame.recursiveReplacement 3761254930922207324
```
