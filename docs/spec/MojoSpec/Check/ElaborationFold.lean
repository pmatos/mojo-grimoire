import VersoManual
import MojoGrimoire.Check.ElaborationFold
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Constant conditions after elaboration" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.FoldPreservation.folding_strip MojoGrimoire.Check.FoldPreservation.listFolds_strip MojoGrimoire.Check.FoldPreservation.placeFolds_strip MojoGrimoire.Check.FoldPreservation.folding_of_strip_eq MojoGrimoire.Check.FoldPreservation.listFolds_of_strip_eq MojoGrimoire.Check.FoldPreservation.placeFolds_of_strip_eq
Erasing cleanup and temporary fills preserves the integer and truth values of an expression and its folded-code diagnostic. The same holds for all operands of a call or literal and all indices of a place. Any two expressions that erase to the same terms therefore have identical folding results.
:::

:::readable MojoGrimoire.Check.FoldPreservation.folds_append MojoGrimoire.Check.FoldPreservation.folds_drops MojoGrimoire.Check.FoldPreservation.folds_dropList MojoGrimoire.Check.FoldPreservation.folds_dropsAfter MojoGrimoire.Check.FoldPreservation.folds_assign MojoGrimoire.Check.FoldPreservation.folds_elabStmt MojoGrimoire.Check.FoldPreservation.folds_elabBlockLive MojoGrimoire.Check.FoldPreservation.folds_elabBody
A block holds a folded expression when either half of a concatenation does. Inserted strict and conditional drops contribute none, whether a list of them or the drops of a statement's values with the kept ones last. Liveness can insert them before an assignment, on branch and loop edges, or around a body without changing the observation.
:::

:::readable MojoGrimoire.Check.folds_skipEntry
Skipping the entry drop of an `out` result keeps the dead constant tests.
:::

:::readable MojoGrimoire.Check.FoldPreservation.folds_tempDecls MojoGrimoire.Check.FoldPreservation.folds_withTemps MojoGrimoire.Check.FoldPreservation.folds_tempStmt MojoGrimoire.Check.FoldPreservation.folds_tempBlock
Naming temporaries inserts blank declarations before an expression that still computes the same value. Conditions in nested blocks and in the remaining statements are therefore preserved throughout the temporary-naming pass.
:::

:::readable MojoGrimoire.Check.folds_insertRead MojoGrimoire.Check.folds_readStmt MojoGrimoire.Check.folds_readBlock MojoGrimoire.Check.folds_ordered
Moving the drops of the fields of a `deinit` parameter into the order an operation reads them keeps the dead constant tests: a drop tests nothing, and the conditions and nested blocks stay the same.
:::

:::readable MojoGrimoire.Check.programFolds_elabProgram
Validation checks constant conditions for precisely the same programs in source form and in explicit form. The proof follows expressions, indexed places, nested branches and loops, functions, initializers, methods and destructors. Generated blank variables and destruction statements add no constant conditions. The equality holds for all programs and covers both folded dead code and disagreements about integer precision.
:::

```pins
MojoGrimoire.Check.FoldPreservation.folding_strip 16360967397011593442

MojoGrimoire.Check.FoldPreservation.listFolds_strip 2881455521271433248

MojoGrimoire.Check.FoldPreservation.placeFolds_strip 15208089144353568171

MojoGrimoire.Check.FoldPreservation.folding_of_strip_eq 12872856761634863292

MojoGrimoire.Check.FoldPreservation.listFolds_of_strip_eq 17072489351286445152

MojoGrimoire.Check.FoldPreservation.placeFolds_of_strip_eq 12551745029918484080

MojoGrimoire.Check.FoldPreservation.folds_append 14652623800348051682

MojoGrimoire.Check.FoldPreservation.folds_drops 10637121413232391479

MojoGrimoire.Check.FoldPreservation.folds_dropsAfter 10708451972214153994

MojoGrimoire.Check.FoldPreservation.folds_assign 7681764501183496729

MojoGrimoire.Check.FoldPreservation.folds_elabStmt 17326985272663634019

MojoGrimoire.Check.FoldPreservation.folds_elabBlockLive 15563020251170295666

MojoGrimoire.Check.FoldPreservation.folds_elabBody 3223326251423548438

MojoGrimoire.Check.folds_skipEntry 15458633847652231931

MojoGrimoire.Check.FoldPreservation.folds_tempDecls 2075742826078322228

MojoGrimoire.Check.FoldPreservation.folds_withTemps 7470813583716411067

MojoGrimoire.Check.FoldPreservation.folds_tempStmt 11901303225422487265

MojoGrimoire.Check.FoldPreservation.folds_tempBlock 15544681188352034152

MojoGrimoire.Check.programFolds_elabProgram 5032409315274546892

MojoGrimoire.Check.FoldPreservation.folds_dropList 17583858499744915428

MojoGrimoire.Check.folds_insertRead 9402759335565057489

MojoGrimoire.Check.folds_readStmt 13584677859566749977

MojoGrimoire.Check.folds_readBlock 6717412360959894343

MojoGrimoire.Check.folds_ordered 15543426258246656803
```
