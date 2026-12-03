import VersoManual
import MojoGrimoire.Soundness.ScalarMain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Soundness for integer and Boolean programs" =>

:::moduleDocs (fingerprint := "17375644740740744302")
:::

:::readable MojoGrimoire.Soundness.runScalarMain (fingerprint := "15399298442250195796")
Every accepted source program with one scalar main runs its single elaboration at any fuel and available stack depth without a stuck or rejected outcome. The proof uses the executable checker’s successful flow pass, the unchanged scalar elaboration, the interpreter’s block execution, and destruction of the final owned locals.
:::

:::readable MojoGrimoire.Soundness.soundScalarMain (fingerprint := "14632876175780509641")
At the driver’s default depth this establishes the source soundness obligation for the entire scalar grammar. The grammar includes blank or initialized local declarations, assignment, arithmetic, comparison, short-circuit logic, print, if and while.
:::
