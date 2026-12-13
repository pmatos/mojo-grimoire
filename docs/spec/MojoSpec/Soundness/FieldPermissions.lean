import VersoManual
import MojoGrimoire.Soundness.FieldPermissions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Permission to pass on a borrow" =>

:::moduleDocs
:::

Suppose a function receives a mutable pair as `q`. It can lend `q.a` and `q.b` to two mutable parameters in one call. If `q` itself names `p.left`, both writes stay within `p.left`.

:::readable MojoGrimoire.Soundness.FieldSource.plain
A direct field chain is a plain expression. Its validation needs no contextual type for a list literal.
:::

:::readable MojoGrimoire.Soundness.FieldPermissions MojoGrimoire.Soundness.ParamCellsAt.permissions MojoGrimoire.Soundness.FieldPermissions.weaken
Every mutable parameter starts with permission to write the entire part that its binding names. A change to information about initialization preserves that permission when the names, types and access modes stay the same.
:::

:::readable MojoGrimoire.Soundness.execFieldStep
A statement that changes only such information about variables and continues normally passes the same environment and permissions to the remaining statements.
:::

:::readable MojoGrimoire.Soundness.FieldPermissions.covers MojoGrimoire.Soundness.checkedFieldCall
A valid ordinary call statement with direct arguments can lend a mutable parameter or one of its fields for writing. Each mutable argument names a path within an existing permission. Suppose the called body obeys its own permissions at smaller fuel. For a function with no reference result in a valid program without destructors, discarding the result then keeps the same variables and respects the enclosing permissions on struct cells.
:::

```pins
MojoGrimoire.Soundness.FieldPermissions 16690024925150389935

MojoGrimoire.Soundness.ParamCellsAt.permissions 17680837824801576128

MojoGrimoire.Soundness.FieldPermissions.weaken 16584739166318264268

MojoGrimoire.Soundness.execFieldStep 1570594500699999396

MojoGrimoire.Soundness.FieldPermissions.covers 4880802780205780096

MojoGrimoire.Soundness.checkedFieldCall 12324928857165527837

MojoGrimoire.Soundness.FieldSource.plain 12651644319984534109
```
