import VersoManual
import MojoGrimoire.Soundness.StructArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a construction to a struct parameter" =>

:::moduleDocs (fingerprint := "8045433365522658172")
:::

A struct parameter is passed by reference. A construction passed to it is evaluated into a temporary, a new cell at the end of the store, which holds a whole value of the parameter's type; an argument passed to a scalar parameter makes no temporary. Evaluating the arguments of a call to a function of the fragment, in order, gives each parameter its argument and makes the temporaries past every cell of the caller.

:::readable MojoGrimoire.Soundness.pendingTemps MojoGrimoire.Soundness.tempLocs_map MojoGrimoire.Soundness.pendingTemps_cons (fingerprint := "10469709216328837550")
*Definition: the temporaries of evaluated arguments.* They are the cells of the arguments made as temporaries, in order: those of the first argument, then those of the rest.
:::

:::readable MojoGrimoire.Soundness.passedByValue_struct (fingerprint := "9615658252665211129")
A struct parameter is `read` and passed by reference.
:::

:::readable MojoGrimoire.Soundness.ArgParam MojoGrimoire.Soundness.ArgParam.scalar MojoGrimoire.Soundness.ArgParam.struct MojoGrimoire.Soundness.ArgParam.owned (fingerprint := "16501182272808339403")
*Definition: a parameter an argument may be passed to.* It is `read`, `var` or `mut`, and passed by reference only when it is `mut` or a struct parameter. Each scalar parameter, each struct parameter and each field of a fieldwise initializer, which takes it `var`, is one.
:::

:::readable MojoGrimoire.Soundness.prepareArg_struct (fingerprint := "7099411465523018198")
An argument of a struct parameter, a construction of a whole value of its type, is evaluated into a temporary at the end of the store, which the parameter is bound to; it overwrites no cell of the caller and is passed `mut` nowhere.
:::

:::readable MojoGrimoire.Soundness.pendingTemps_scalar MojoGrimoire.Soundness.evalArgs_typed (fingerprint := "7358258257085637902")
An argument passed to a scalar parameter makes no temporary. Evaluating typed arguments in order gives each parameter its argument and makes every temporary past the cells of the caller, as the evaluation of each argument does.
:::
