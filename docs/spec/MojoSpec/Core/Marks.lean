import VersoManual
import MojoGrimoire.Core.Marks
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Instructions on the run itself: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.markInstructions
*Definition: the instructions on the run itself.* `llvm.frameaddress` gives the
address of the frame of the function that asks, and `llvm.stacksave` that of the end
of the stack. `llvm.eh.sjlj.setjmp` sets a mark, and `llvm.eh.sjlj.longjmp` jumps to one.
:::

```pins

MojoGrimoire.Core.markInstructions 13033274333184475852
```
