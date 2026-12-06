import VersoManual
import MojoGrimoire.Soundness.ListDecl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declaring a list local" =>

:::moduleDocs (fingerprint := "15812505834727977438")
:::

The declaration of a list local, `var xs: List[u] = [e₁, …, eₙ]` or `List[u]()`, with `u` an `Int` or a `Bool`, runs its literal first, which may overwrite the store by calling functions, and puts the list in a new cell past every cell the literal leaves.

:::readable MojoGrimoire.Soundness.execListDecl (fingerprint := "5239912708090119846")
When every function is safe to call below the fuel and the store agrees with the frame of the variables, a list declaration of a fresh name with a literal of well-typed scalar elements binds the name to a new owned cell that holds the list, extends the frame with the list local, initialized, and changes no cell but those of the variables and the new one.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.declareList (fingerprint := "9342752635437310035")
Declaring a list local therefore extends the block's local scope by one fresh binding, at every budget.
:::
