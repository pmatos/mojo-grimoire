import VersoManual
import MojoGrimoire.Parse.InferOne
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inference of one function" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Ready MojoGrimoire.Parse.inferredSignatures MojoGrimoire.Parse.Ready.of MojoGrimoire.Parse.ready
*Definition: declarations made ready.* What a function's body can use of the
other declarations of a program is their names and signatures, not their
bodies. These follow from the declarations alone: the names of overloads, the
methods that traits supply, the types of tuples in the signatures and the
structs that the declarations resolve in their order.
:::

:::readable MojoGrimoire.Parse.Ready.withInstances MojoGrimoire.Parse.Ready.rounds MojoGrimoire.Parse.needsCopies MojoGrimoire.Parse.Ready.infer
*Rule: inference of one function.* The types in the body of a function that
stands after the other declarations of a program are those that inference of
the whole program gives it. The instances of generic functions, the types of
tuples and the functions of the prelude that the body needs are found in
rounds, as for a program. What its calls that never return use is written out
last. A function with a parameter `*xs` has a copy for each number of arguments
that calls give it, so there the body counts with the whole program.
:::

```pins
MojoGrimoire.Parse.Ready 4193226569519786917

MojoGrimoire.Parse.inferredSignatures 4763485851361742194

MojoGrimoire.Parse.Ready.of 18329890110330568087

MojoGrimoire.Parse.ready 9647633015386972413

MojoGrimoire.Parse.Ready.withInstances 11291186685270983096

MojoGrimoire.Parse.Ready.rounds 10918514633374004786

MojoGrimoire.Parse.Ready.infer 11000729661508151773

MojoGrimoire.Parse.needsCopies 13422191165741174501
```
