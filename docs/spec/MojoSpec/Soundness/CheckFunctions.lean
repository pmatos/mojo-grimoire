import VersoManual
import MojoGrimoire.Soundness.CheckFunctions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking every function" =>

:::moduleDocs (fingerprint := "2904685614536409666")
:::

A valid program may declare any number of functions, in any recorded declaration order. Lifetime validation covers the body of each of them, and the program has a `main` to run.

:::readable MojoGrimoire.Soundness.accepted_phases (fingerprint := "12705420851103616722")
Acceptance of a program supplies the missing-return reports from the type phase and a successful flow check using those reports.
:::

:::readable MojoGrimoire.Soundness.funStart MojoGrimoire.Soundness.funStart_vars_nil (fingerprint := "6033914332764938802")
In its ordinary pass, validation starts the body of a function with its parameters as its only locals, each held as its convention says, with reachable control flow and the lifetime obligations that apply at the end of a variable's lifetime. A function without parameters starts with no locals.
:::

:::readable MojoGrimoire.Soundness.checkFun_block (fingerprint := "12222599897277371087")
When a function passes validation, its whole body passed validation from that starting frame.
:::

:::readable MojoGrimoire.Soundness.accepted_fun_flow MojoGrimoire.Soundness.accepted_main MojoGrimoire.Soundness.accepted_fun_block (fingerprint := "2497382439948079127")
In a valid program, every declared function passes lifetime validation, even one that is never called and even when the recorded declaration order is incomplete. The program declares a `main`, which is the function a run looks up, and its whole body passed lifetime validation from the frame of its parameters.
:::

:::readable MojoGrimoire.Soundness.forIn_yields MojoGrimoire.Soundness.located_ok (fingerprint := "6508981900232276926")
A loop that continues at every step keeps a reflexive and transitive relation from its start to its end, together with what each element's step establishes when the relation preserves it. A successful check of a body, located at the body's name, reports its missing return there.
:::

:::readable MojoGrimoire.Soundness.checkTypes_fun MojoGrimoire.Soundness.accepted_fun_ends (fingerprint := "9082991964538059359")
The type phase checks the body of every declared function and reports its missing return, if any, at the function's name: a body whose end is reachable in a function that returns a result. A valid program has no missing return, so in each function the type phase finds the end of the body unreachable unless the function returns `None`.
:::
