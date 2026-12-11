import VersoManual
import MojoGrimoire.Soundness.InitializerConstructCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Fieldwise construction in an initializer" =>

:::moduleDocs
:::

An initializer can build a field from a fieldwise construction while other fields of `self` are still blank.

:::readable MojoGrimoire.Soundness.checkedFieldArgument
Each field takes its argument by value. For a variable, the argument records its place for a later read. An integer or Boolean literal records no place.
:::

:::readable MojoGrimoire.Soundness.checkedInitializerConstruct
For a fieldwise construction of the fragment with these arguments, successful lifetime validation at a reachable point preserves the surrounding frame apart from the record of changes. In particular, it leaves the pending parts of `self` unchanged. The assignment that uses the construction then determines which part is filled.
:::

```pins
MojoGrimoire.Soundness.checkedFieldArgument 233470200504070694

MojoGrimoire.Soundness.checkedInitializerConstruct 15843583273261992377
```
