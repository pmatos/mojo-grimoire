import VersoManual
import MojoGrimoire.Soundness.InitializerBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Completing a receiver by field assignments" =>

:::moduleDocs
:::

Consider a straight-line initializer that writes fields of `self` and may change its mutable parameters. The point at which a field can be read depends on which assignments precede the read.

:::readable MojoGrimoire.Soundness.InitializerSource MojoGrimoire.Soundness.InitializerWrites
Each assignment targets a declared receiver field or a mutable scalar parameter. The source may be a scalar literal, a scalar parameter or a scalar field of the receiver. When all ordinary parameters are scalars with ordinary names and the functions belong to the shared fragment, a scalar source can also be an expression independent of the receiver, including nested function calls. The first field assignment to an empty receiver can also construct a struct field by field from literals and scalar parameters. The arguments match the declared field types in order.
:::

:::readable MojoGrimoire.Soundness.InitializerSource.mode MojoGrimoire.Soundness.InitializerSource.checked
These expressions need no contextual list type, and validating them for the given assignment target agrees with validating them as values. For a live, successfully validated assignment, the source supplies a whole value without changing the receiver. The old part is empty or has a scalar type.
:::

:::readable MojoGrimoire.Soundness.InitializerWrites.plain MojoGrimoire.Soundness.InitializerWrites.run
A sequence of these assignments has no value return or loop exit. Each assignment preserves the types of the parameter cells. The values in scalar cells may change, and new cells can be allocated. Validation at the reachable end requires that no part of the receiver remain uninitialized. On successful execution, no receiver path is pending at that end.
:::

:::readable MojoGrimoire.Soundness.safeInitializerWrites MojoGrimoire.Soundness.safeSourceInitializerWrites
In an accepted program without destructors, take an explicit initializer with `out self` followed by scalar or borrowed struct parameters and a body of these assignments. To apply the initializer body rule, assume that if the program is in the shared fragment, its functions can run safely at smaller fuel. For a source program, validation supplies this fact. Cleanup of owned parameters leaves the completed receiver intact, and every borrowed parameter still holds a whole value of its type.
:::

:::readable MojoGrimoire.Soundness.evalInitializerWrites
Consider a construction used as a value, with no inserted drops at the call. Assume a valid caller frame, suitable arguments and safe calls at smaller fuel. The initializer above completes the receiver before the first read. Cleanup of argument temporaries preserves it for the second read. A successful construction supplies a whole struct, and among the caller’s original cells only scalar variables may change.
:::

```pins
MojoGrimoire.Soundness.InitializerSource 15349028518227952363

MojoGrimoire.Soundness.InitializerWrites 12902376022265993432

MojoGrimoire.Soundness.InitializerSource.mode 12491465066539824549

MojoGrimoire.Soundness.InitializerSource.checked 17146111169026289980

MojoGrimoire.Soundness.InitializerWrites.plain 6318813991765159881

MojoGrimoire.Soundness.InitializerWrites.run 5348052558511120957

MojoGrimoire.Soundness.safeInitializerWrites 9556095101628097341

MojoGrimoire.Soundness.evalInitializerWrites 13923391908367763879

MojoGrimoire.Soundness.safeSourceInitializerWrites 1776427243454802369
```
