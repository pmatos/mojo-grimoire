import VersoManual
import MojoGrimoire.Soundness.StructArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Borrowing lists and structs as arguments" =>

:::moduleDocs
:::

A struct parameter borrows a place in the caller’s store or a temporary by reference. A construction passed to it is evaluated into a temporary, a new cell at the end of the store, which holds a whole value of the parameter's type; an argument passed to a scalar parameter makes no temporary. Evaluating the arguments of a call to a function of the fragment, in order, gives each parameter its argument and makes the temporaries past every cell of the caller.

:::readable MojoGrimoire.Soundness.pendingTemps MojoGrimoire.Soundness.tempLocs_map MojoGrimoire.Soundness.pendingTemps_cons
*Definition: the temporaries of evaluated arguments.* They are the cells of the arguments made as temporaries, in order: those of the first argument, then those of the rest. The cell that an element of an `Int` passed `mut` is copied into is one too.
:::

:::readable MojoGrimoire.Soundness.passedByValue_struct
A struct parameter is `read` and passed by reference.
:::

:::readable MojoGrimoire.Soundness.ArgParam MojoGrimoire.Soundness.ArgParam.scalar MojoGrimoire.Soundness.ArgParam.struct MojoGrimoire.Soundness.ArgParam.owned
*A parameter of the scalar and struct fragment.* It is `read`, `var` or `mut`, and passed by reference only when it is `mut` or a struct parameter. Each scalar parameter, each struct parameter and each field of a fieldwise initializer, which takes it `var`, is one.
:::

:::readable MojoGrimoire.Soundness.prepareArg_listRoot MojoGrimoire.Soundness.prepareArg_readList
Preparing a list variable for a `read` or `mut` list parameter gives
its existing root without allocating a temporary. For a `read` parameter
of the same type, an initialized list of scalars supplies a valid
argument even when forwarding a read-only parameter.
:::

:::readable MojoGrimoire.Soundness.prepareArg_forward
Passing a read-only struct parameter on uses its existing cell and path. Passing a struct field appends the steps to that path. Neither form changes the store or contributes a mutable place or temporary.
:::

:::readable MojoGrimoire.Soundness.prepareArg_struct
A construction passed to a struct parameter produces a whole value of its type. Evaluation of the arguments and execution of an explicit initializer may overwrite caller scalars. Allocating the temporary at the end of the store preserves existing cells. The parameter borrows this temporary and contributes no mutable place.
:::

:::readable MojoGrimoire.Soundness.pendingTemps_scalar MojoGrimoire.Soundness.evalArgs_typed
An argument passed to a scalar parameter makes no temporary, unless it is the element of an `Int`, whose temporary the step after preparing it makes. Evaluating typed arguments in order gives each parameter its argument. The mutable places in the result are exactly the cells of the variables passed `mut`, in order. Each temporary is fresh and lies past the caller's cells. No argument of the function is the temporary of an element of an `Int`.
:::

```pins
MojoGrimoire.Soundness.prepareArg_listRoot 1155998376030220214

MojoGrimoire.Soundness.prepareArg_readList 13959670070049691806

MojoGrimoire.Soundness.pendingTemps 105663160192136202

MojoGrimoire.Soundness.tempLocs_map 17118758109380229822

MojoGrimoire.Soundness.pendingTemps_cons 5686881361084162637

MojoGrimoire.Soundness.passedByValue_struct 9615658252665211129

MojoGrimoire.Soundness.ArgParam 11630657982489956540

MojoGrimoire.Soundness.ArgParam.scalar 12003535900197430919

MojoGrimoire.Soundness.ArgParam.struct 5127557267056559455

MojoGrimoire.Soundness.ArgParam.owned 6549721995109019276

MojoGrimoire.Soundness.prepareArg_struct 7390851946358683784

MojoGrimoire.Soundness.pendingTemps_scalar 18295250597857767148

MojoGrimoire.Soundness.evalArgs_typed 10500707211377332671

MojoGrimoire.Soundness.prepareArg_forward 978634658683275615
```
