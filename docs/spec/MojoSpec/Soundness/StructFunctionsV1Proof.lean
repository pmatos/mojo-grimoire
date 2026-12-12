import VersoManual
import MojoGrimoire.Soundness.StructFunctionsV1Proof
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness of forwarding and explicit initialization" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.noIndex MojoGrimoire.Soundness.StructFunctions.v1.noElement
No argument of this fragment is a list element. In particular, a mutable scalar parameter of an explicit initializer cannot receive a list element.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.expr_ops MojoGrimoire.Soundness.StructFunctions.v1.argument_ops MojoGrimoire.Soundness.StructFunctions.v1.arguments_ops
Each scalar expression and each ordinary argument belongs to the shared grammar. The inclusion for a complete argument list also accounts for each forwarded struct borrow at its read-only parameter.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.argument_uses MojoGrimoire.Soundness.StructFunctions.v1.arguments_uses MojoGrimoire.Soundness.StructFunctions.v1.operand
An argument or argument list that names list locals only in calls of the standard library's `len` satisfies the shared restrictions on list uses. This gives both the expression and list conditions of a scalar operand.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.stmt_ops MojoGrimoire.Soundness.StructFunctions.v1.block_ops MojoGrimoire.Soundness.StructFunctions.v1.ops MojoGrimoire.Soundness.StructFunctions.ops
Each statement and block in the wider grammar belongs to the shared fragment with no reference bindings. In particular, `StructFunctions`, also called `StructFunctions.v1`, is contained in `OpFunctions`.
:::

:::readable MojoGrimoire.Soundness.soundStructFunctionsV1 MojoGrimoire.Soundness.soundStructFunctions
For every amount of fuel, a valid source program in `StructFunctions` run with destruction made explicit finishes, exhausts fuel or depth, or stops at an out-of-bounds index. No ownership or type error can occur.
:::

```pins
MojoGrimoire.Soundness.StructFunctions.v1.noIndex 17874328815508845423

MojoGrimoire.Soundness.StructFunctions.v1.noElement 5834221346344539132

MojoGrimoire.Soundness.StructFunctions.v1.expr_ops 5125028672107980063

MojoGrimoire.Soundness.StructFunctions.v1.argument_ops 9271354591628022068

MojoGrimoire.Soundness.StructFunctions.v1.arguments_ops 8478268106965221803

MojoGrimoire.Soundness.StructFunctions.v1.argument_uses 3160163016367764749

MojoGrimoire.Soundness.StructFunctions.v1.arguments_uses 5912789937672067855

MojoGrimoire.Soundness.StructFunctions.v1.operand 8133880111381960738

MojoGrimoire.Soundness.StructFunctions.v1.stmt_ops 6101428485538155341

MojoGrimoire.Soundness.StructFunctions.v1.block_ops 507115226787824585

MojoGrimoire.Soundness.StructFunctions.v1.ops 14957128460429426644

MojoGrimoire.Soundness.StructFunctions.ops 15162408507764474247

MojoGrimoire.Soundness.soundStructFunctionsV1 6438338515641335279

MojoGrimoire.Soundness.soundStructFunctions 14227970972729617217
```
