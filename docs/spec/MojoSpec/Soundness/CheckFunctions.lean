import VersoManual
import MojoGrimoire.Soundness.CheckFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking every function" =>

:::moduleDocs (fingerprint := "1556350297796895296")
:::

A valid program may declare any number of functions, in any recorded declaration order. Lifetime validation covers the body of each of them, and the program has a `main` to run.

:::readable MojoGrimoire.Soundness.funStart MojoGrimoire.Soundness.funStart_params_nil (fingerprint := "15940295103630216644")
Validation starts the body of a function with its parameters as its only locals, each held as its convention says, with reachable control flow and the lifetime obligations that apply at the end of a variable's lifetime. A function without parameters starts from the same empty frame as main.
:::

:::readable MojoGrimoire.Soundness.checkFun_block (fingerprint := "12222599897277371087")
When a function passes validation, its whole body passed validation from that starting frame.
:::

:::readable MojoGrimoire.Soundness.accepted_fun_flow MojoGrimoire.Soundness.accepted_main MojoGrimoire.Soundness.accepted_fun_block (fingerprint := "2497382439948079127")
In a valid program, every declared function passes lifetime validation, even one that is never called and even when the recorded declaration order is incomplete. The program declares a `main`, which is the function a run looks up, and its whole body passed lifetime validation from the frame of its parameters.
:::
