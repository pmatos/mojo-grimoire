import VersoManual
import MojoGrimoire.Soundness.MixedCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking field and expression arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.MixedParam MojoGrimoire.Soundness.MixedParam.body MojoGrimoire.Soundness.MixedParam.noOut MojoGrimoire.Soundness.MixedParam.type
Ordinary calls in this rule take scalar parameters and read-only or mutable struct borrows. There is no output parameter.
:::

:::readable MojoGrimoire.Soundness.MixedArguments MojoGrimoire.Soundness.CallPolicy.mixed
A mutable argument must start at a writable variable and follow a declared path. Each mutable borrow must be disjoint from every other borrow. Read-only borrows may overlap. A copied scalar contributes no location for this purpose.
:::

:::readable MojoGrimoire.Soundness.MixedInput MojoGrimoire.Soundness.checkedMixedCall
For direct arguments, validation uses the declared fields of the variable. For each other argument, suppose its argument check gives a derivation at its parameter’s type and records its read places. If the call validates and the function name is visible, the call has the declared result type.
:::

```pins
MojoGrimoire.Soundness.MixedParam 249317528853137942

MojoGrimoire.Soundness.MixedParam.body 11213396319495651900

MojoGrimoire.Soundness.MixedParam.noOut 18262045173426646676

MojoGrimoire.Soundness.MixedParam.type 1820169692801960661

MojoGrimoire.Soundness.MixedArguments 17368765526015719841

MojoGrimoire.Soundness.CallPolicy.mixed 8036183070951247829

MojoGrimoire.Soundness.MixedInput 11525042469698817702

MojoGrimoire.Soundness.checkedMixedCall 1040525906259104841
```
