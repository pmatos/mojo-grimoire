import VersoManual
import MojoGrimoire.Soundness.InitializerReplace
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Replacing the receiver on return" =>

:::moduleDocs
:::

An initializer can return a value of the struct it builds. The value becomes the new `self`. The order of evaluation depends on whether the expression reads the old `self`.

:::readable MojoGrimoire.Soundness.clearedReceiver MojoGrimoire.Soundness.dropInitializerReceiver
Assume that the program declares no destructor and the old receiver is empty or whole. Ending the old receiver leaves an empty cell alone and replaces a whole value with its blank. All other cells keep their contents.
:::

:::readable MojoGrimoire.Soundness.assignInitializerReceiver
Assigning the whole result to the cleared receiver leaves no uninitialized path. Among the original cells besides the receiver, only scalar parameter cells can change.
:::

:::readable MojoGrimoire.Soundness.takeInitializerTemp MojoGrimoire.Soundness.cleanupInitializerTemp
If the expression reads `self`, save the result in a fresh temporary before ending the old receiver. Moving the result out leaves a blank in the temporary. Cleanup visits the ordinary parameters first. None names the temporary’s cell, so cleanup still finds that cell empty and skips it.
:::

:::readable MojoGrimoire.Soundness.returnAfterReplacement MojoGrimoire.Soundness.execInitializerReturn
If the expression does not read `self`, end the old receiver before evaluating the expression. In either order, assume that at smaller fuel the expression safely supplies a whole struct from the corresponding store. It may allocate and may change ordinary scalar parameters. With scalar or borrowed struct parameters, the return leaves a completed receiver and preserves whole values for the borrowed parameters. No statement following the return executes.
:::

:::readable MojoGrimoire.Soundness.initialReceiver MojoGrimoire.Soundness.safeInitializerReplacement
When an accepted initializer opens with a value return, its receiver starts empty if the struct has fields and whole if it has none. In both cases the expression rule may assume only that the receiver has its declared layout and that the root is pending. With the preceding assumptions, the whole body then satisfies the construction rule.
:::

```pins
MojoGrimoire.Soundness.clearedReceiver 11578220447136030653

MojoGrimoire.Soundness.dropInitializerReceiver 7933871713046037464

MojoGrimoire.Soundness.assignInitializerReceiver 11572033065078630674

MojoGrimoire.Soundness.takeInitializerTemp 14425947143689588806

MojoGrimoire.Soundness.cleanupInitializerTemp 12554608748632423754

MojoGrimoire.Soundness.returnAfterReplacement 3752910771870622639

MojoGrimoire.Soundness.execInitializerReturn 16787921988610187716

MojoGrimoire.Soundness.safeInitializerReplacement 12595669645158559562

MojoGrimoire.Soundness.initialReceiver 12583444350125751324
```
