import VersoManual
import MojoGrimoire.Parse.InferOne
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inference of one function" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Ready MojoGrimoire.Parse.inferredSignatures MojoGrimoire.Parse.Ready.of MojoGrimoire.Parse.ready MojoGrimoire.Parse.Ready.join MojoGrimoire.Parse.Ready.grown MojoGrimoire.Parse.Ready.declared MojoGrimoire.Parse.Ready.follow
*Definition: declarations made ready.* What a function's body can use of the
other declarations of a program is their names and signatures, not their
bodies. These follow from the declarations alone: the names of overloads, the
methods that traits supply, the types of tuples in the signatures and the
structs that the declarations resolve in their order.

A program that has more declarations than before gives the earlier ones the
same names and signatures. Only the new ones and those that share a name with
them are made ready, among the declarations that they name.
:::

:::readable MojoGrimoire.Parse.Ready.withInstances MojoGrimoire.Parse.Ready.rounds MojoGrimoire.Parse.Ready.infer
*Rule: inference of one function.* The types in the body of a function that
stands after the other declarations of a program are those that inference of
the whole program gives it. The instances of generic functions, the types of
tuples and the functions of the prelude that the body needs are found in
rounds, as for a program.
:::

```pins
MojoGrimoire.Parse.Ready.follow 3505803573449587175

MojoGrimoire.Parse.Ready.declared 7330989615699461295

MojoGrimoire.Parse.Ready.grown 16785415466220342285

MojoGrimoire.Parse.Ready.join 11901845003410603217


MojoGrimoire.Parse.Ready 8970814407750655641

MojoGrimoire.Parse.inferredSignatures 4763485851361742194

MojoGrimoire.Parse.Ready.of 9462743024760301114

MojoGrimoire.Parse.ready 1868086210951448908

MojoGrimoire.Parse.Ready.withInstances 14680875846838803951

MojoGrimoire.Parse.Ready.rounds 7221415833792042804

MojoGrimoire.Parse.Ready.infer 14381596266728974550

```
