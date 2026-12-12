import VersoManual
import MojoGrimoire.Soundness.CheckFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking every function" =>

:::moduleDocs
:::

A valid program may declare any number of functions, in any recorded declaration order. Lifetime validation covers the body of each of them, and the program has a `main` to run.

:::readable MojoGrimoire.Soundness.accepted_phases
Acceptance of a program supplies the missing-return reports from the type phase and a successful flow check using those reports.
:::

:::readable MojoGrimoire.Soundness.funStart
In its ordinary pass, validation starts the body of a function with its parameters as its only locals, each held as its convention and the receiver rules say, with reachable control flow, the lifetime obligations that apply at the end of a variable's lifetime, and the structs that the program's declarations resolve in their order.
:::

:::readable MojoGrimoire.Soundness.accepted_params_distinct
The parameters of every function of a valid program have distinct names.
:::

:::readable MojoGrimoire.Soundness.checkFun_block
When a function passes validation, its whole body passed validation from that starting frame.
:::

:::readable MojoGrimoire.Soundness.accepted_fun_flow MojoGrimoire.Soundness.accepted_main MojoGrimoire.Soundness.accepted_fun_block
In a valid program, every declared function passes lifetime validation, even one that is never called and even when the recorded declaration order is incomplete. The program declares a `main`, which is the function a run looks up, and its whole body passed lifetime validation from the frame of its parameters.
:::

:::readable MojoGrimoire.Soundness.forIn_yields MojoGrimoire.Soundness.located_ok
A loop that continues at every step keeps a reflexive and transitive relation from its start to its end, together with what each element's step establishes when the relation preserves it. A successful check of a body, located at the body's name, reports its missing return there.
:::

:::readable MojoGrimoire.Soundness.checkTypes_fun MojoGrimoire.Soundness.accepted_fun_ends MojoGrimoire.Soundness.accepted_main_params
The type phase checks the body of every declared function and reports its missing return, if any, at the function's name: a body whose end is reachable in a function that returns a result. It also requires that `main` takes no parameters, so the `main` of a valid program takes none. A valid program has no missing return, so in each function the type phase finds the end of the body unreachable unless the function returns `None`.
:::

```pins
MojoGrimoire.Soundness.accepted_phases 16136698791842712591

MojoGrimoire.Soundness.funStart 15344917829292301524

MojoGrimoire.Soundness.accepted_params_distinct 6961534818665768598

MojoGrimoire.Soundness.checkFun_block 12748539274638264462

MojoGrimoire.Soundness.accepted_fun_flow 8075931764978663909

MojoGrimoire.Soundness.accepted_main 18226230987315407491

MojoGrimoire.Soundness.accepted_fun_block 6659253271750797965

MojoGrimoire.Soundness.forIn_yields 11772930289209094070

MojoGrimoire.Soundness.located_ok 4933305447829888195

MojoGrimoire.Soundness.checkTypes_fun 583677023425866217

MojoGrimoire.Soundness.accepted_fun_ends 16867309152163910751

MojoGrimoire.Soundness.accepted_main_params 255468418511041007
```
