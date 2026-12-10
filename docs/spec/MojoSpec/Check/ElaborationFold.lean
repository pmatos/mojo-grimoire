import VersoManual
import MojoGrimoire.Check.ElaborationFold
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constant conditions after elaboration" =>

:::moduleDocs (fingerprint := "4749583557946114870")
:::

:::readable MojoGrimoire.Check.FoldPreservation.folding_strip MojoGrimoire.Check.FoldPreservation.listFolds_strip MojoGrimoire.Check.FoldPreservation.placeFolds_strip MojoGrimoire.Check.FoldPreservation.folding_of_strip_eq MojoGrimoire.Check.FoldPreservation.listFolds_of_strip_eq MojoGrimoire.Check.FoldPreservation.placeFolds_of_strip_eq (fingerprint := "5101718332830116266")
Erasing cleanup and temporary fills preserves the integer and truth values of an expression and its folded-code diagnostic. The same holds for all operands of a call or literal and all indices of a place. Any two expressions that erase to the same terms therefore have identical folding results.
:::

:::readable MojoGrimoire.Check.FoldPreservation.folds_append MojoGrimoire.Check.FoldPreservation.folds_drops MojoGrimoire.Check.FoldPreservation.folds_dropList MojoGrimoire.Check.FoldPreservation.folds_dropsAfter MojoGrimoire.Check.FoldPreservation.folds_assign MojoGrimoire.Check.FoldPreservation.folds_elabStmt MojoGrimoire.Check.FoldPreservation.folds_elabBlockLive MojoGrimoire.Check.FoldPreservation.folds_elabBody (fingerprint := "14952078617840163134")
A block holds a folded expression when either half of a concatenation does. Inserted strict and conditional drops contribute none, whether a list of them or the drops of a statement's values with the kept ones last. Liveness can insert them before an assignment, on branch and loop edges, or around a body without changing the observation.
:::

:::readable MojoGrimoire.Check.folds_skipEntry (fingerprint := "15458633847652231931")
Skipping the entry drop of an `out` result keeps the dead constant tests.
:::

:::readable MojoGrimoire.Check.FoldPreservation.folds_tempDecls MojoGrimoire.Check.FoldPreservation.folds_withTemps MojoGrimoire.Check.FoldPreservation.folds_tempStmt MojoGrimoire.Check.FoldPreservation.folds_tempBlock (fingerprint := "309886303279943157")
Naming temporaries inserts blank declarations before an expression that still computes the same value. Conditions in nested blocks and in the remaining statements are therefore preserved throughout the temporary-naming pass.
:::

:::readable MojoGrimoire.Check.programFolds_elabProgram (fingerprint := "5032409315274546892")
Validation checks constant conditions for precisely the same programs in source form and in explicit form. The proof follows expressions, indexed places, nested branches and loops, functions, initializers, methods and destructors. Generated blank variables and destruction statements add no constant conditions. The equality holds for all programs and covers both folded dead code and disagreements about integer precision.
:::
