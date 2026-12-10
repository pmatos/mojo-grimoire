import VersoManual
import MojoGrimoire.Soundness.RefScalars
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reads and writes through references to scalars" =>

:::moduleDocs
:::

A reference bound with `ref` to an `Int` or a `Bool` variable is bound to that variable's own reference, so the two share one cell. Reading the reference reads the cell. Assigning to the reference first reads the value it refers to, so that value must be initialized. Execution then evaluates the new value, which may itself change the cell through a call that is passed the variable `mut`. Last, it overwrites the cell with a scalar of the same type. These facts are stated over the bindings of execution and a cell of its store, so they hold whichever cells other bindings share.

:::readable MojoGrimoire.Soundness.At.var_ref
A reference that lies at a variable is that variable's own reference.
:::

:::readable MojoGrimoire.Soundness.readRef_var MojoGrimoire.Soundness.readRefVar
*Theorem: reading through a reference.* Let a variable be bound to a reference that lies at the variable `y`, and let the cell of `y` hold a scalar of the type `t` where `y` names it. Then reading the variable gives that scalar and changes nothing. Its value is a value of the type `t`, its operand is the place of `y`, which holds a scalar of the type `t`, and neither changes the store.
:::

:::readable MojoGrimoire.Soundness.assignRef_eq
*Theorem: the order of a write through a reference.* The assignment `r = e`, where `r` is bound with `ref`, reads the value that `r` refers to, then evaluates `e`, then locates `r`.
:::

:::readable MojoGrimoire.Soundness.execRefAssign
*Theorem: writing through a reference.* Let `r` be bound with `ref` to a reference that lies at the variable `y`, whose cell holds a scalar of the type `t` on entry. Let `e` give a value of the type `t` and change at most the scalars of the variables in scope, each to another scalar of the same type. Then `r = e` keeps the variables. It leaves the store that `e` left, with the cell of `y` overwritten by a scalar of the type `t`.
:::

```pins
MojoGrimoire.Soundness.At.var_ref 13288420536716986865

MojoGrimoire.Soundness.readRef_var 8610940087246406852

MojoGrimoire.Soundness.readRefVar 10902528816177837202

MojoGrimoire.Soundness.assignRef_eq 17333713262049075731

MojoGrimoire.Soundness.execRefAssign 9359149064796462939
```
