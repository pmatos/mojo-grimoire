import VersoManual
import MojoGrimoire.Soundness.InitializerBody
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Completing a receiver by field assignments" =>

:::moduleDocs
:::

An initializer may write fields and mutable scalar parameters inside branches and loops. Which fields can be read depends on which assignments precede the read on every path.

:::readable MojoGrimoire.Soundness.InitializerWrites MojoGrimoire.Soundness.InitializerWrites.quiet
Each assignment targets a declared receiver field or a mutable scalar parameter. Both arms of an `if` inherit any guarantee that the receiver is empty. After a branch or inside a loop, this rule makes no such assumption. The block may contain a bare `return` or return an explicit copy of `self` or of a borrowed parameter of the same struct type. When all parameters after the receiver have non-temporary names and functions belong to the shared fragment, a recursive construction can provide a replacement. Its arguments can forward borrowed structs and use scalar expressions, including reads of initialized fields. The same forms of statements may follow a return or a conditional with two returning arms. These blocks contain no `break` or `continue`.
:::

:::readable MojoGrimoire.Soundness.InitializerWrites.staysDead
Once a path becomes unreachable, validation of the remaining statements cannot make it reachable again. These statements still need valid names and types. They impose no further obligation to complete the receiver.
:::

:::readable MojoGrimoire.Soundness.ReceiverFrame.complete
Both fallthrough and a bare return require an exit with no uninitialized part of `self`.
:::

:::readable MojoGrimoire.Soundness.InitializerWrites.valid MojoGrimoire.Soundness.InitializerWrites.run
A nested block can leave some receiver paths pending. Every assignment preserves the types of the parameter cells. A value return can replace the receiver only when the old value’s lifetime may end. Values in scalar cells may change, and new cells can be allocated. Whether a block returns or reaches the end of the initializer, successful execution leaves no receiver path pending.
:::

:::readable MojoGrimoire.Soundness.safeInitializerWrites
In an accepted program without destructors, take an explicit initializer with `out self` followed by scalar or borrowed struct parameters and a body of these assignments, branches, loops and returns. For a struct without fields, the allocated receiver is already whole, so there is no pending path at entry. Otherwise the root starts pending. To apply the initializer body rule, assume that if the program is in the shared fragment, call safety holds at the preceding fuel bound. Induction on fuel justifies each recursive construction, even when the initializer need not terminate. Cleanup of owned parameters leaves the completed receiver intact, and every borrowed parameter still holds a whole value of its type.
:::

:::readable MojoGrimoire.Soundness.evalInitializerWrites
Consider a construction used as a value, with no inserted drops at the call. Assume a valid caller frame, suitable arguments and safe calls at smaller fuel. The initializer above completes the receiver before the first read. Cleanup of argument temporaries preserves it for the second read. A successful construction supplies a whole struct, and among the caller’s original cells only scalar variables may change.
:::

```pins
MojoGrimoire.Soundness.InitializerWrites 13584802866901988283

MojoGrimoire.Soundness.InitializerWrites.quiet 2105158023286600675

MojoGrimoire.Soundness.InitializerWrites.run 11953727113977471043

MojoGrimoire.Soundness.safeInitializerWrites 14512568659319860865

MojoGrimoire.Soundness.evalInitializerWrites 6201462650053070802

MojoGrimoire.Soundness.InitializerWrites.valid 7242718183136730451

MojoGrimoire.Soundness.ReceiverFrame.complete 9743773727781426770

MojoGrimoire.Soundness.InitializerWrites.staysDead 14003192608453867743
```
