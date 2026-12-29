import VersoManual
import MojoGrimoire.Elab.BlockPreparation
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types before destruction" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.BlockPreparation.Types MojoGrimoire.Elab.BlockPreparation.start MojoGrimoire.Elab.BlockPreparation.blank MojoGrimoire.Elab.BlockPreparation.advance MojoGrimoire.Elab.BlockPreparation.advance_eq
*Theorem.* To mark late reads and name temporaries, each statement
needs the types declared so far. It inherits the first type of each
name, including the type of a variable bound by reference. Aliases
and their targets need not pass between these statements.
:::

:::readable MojoGrimoire.Elab.BlockPreparation.mark MojoGrimoire.Elab.BlockPreparation.marks MojoGrimoire.Elab.BlockPreparation.mark_eq MojoGrimoire.Elab.BlockPreparation.marks_eq MojoGrimoire.Elab.BlockPreparation.marked MojoGrimoire.Elab.BlockPreparation.markBlock_eq_marked
*Theorem.* The two arms of a choice see the same incoming types.
A loop body also inherits the types at its test. This gives the
same marks on every late read as looking up types anew.
:::

:::readable MojoGrimoire.Elab.BlockPreparation.number MojoGrimoire.Elab.BlockPreparation.numbers MojoGrimoire.Elab.BlockPreparation.number_eq MojoGrimoire.Elab.BlockPreparation.numbers_eq MojoGrimoire.Elab.BlockPreparation.named MojoGrimoire.Elab.BlockPreparation.namedTemps_eq_named
*Theorem.* Temporary numbers continue from the test into the first
arm and from that arm into the second. Declarations inside an arm
remain local to it. This preserves the complete list of statements,
including the uses kept alive by calls that never return.
:::

```pins
MojoGrimoire.Elab.BlockPreparation.Types 805351193934782498

MojoGrimoire.Elab.BlockPreparation.start 12263646042853107820

MojoGrimoire.Elab.BlockPreparation.blank 7370257007460679570

MojoGrimoire.Elab.BlockPreparation.advance 11997725487253772385

MojoGrimoire.Elab.BlockPreparation.advance_eq 11289759157219675945

MojoGrimoire.Elab.BlockPreparation.mark 11191334994368137424

MojoGrimoire.Elab.BlockPreparation.marks 7749827889132484778

MojoGrimoire.Elab.BlockPreparation.mark_eq 2283134216937576559

MojoGrimoire.Elab.BlockPreparation.marks_eq 4354852961747631134

MojoGrimoire.Elab.BlockPreparation.marked 1223310586206101994

MojoGrimoire.Elab.BlockPreparation.markBlock_eq_marked 1884047801263079381

MojoGrimoire.Elab.BlockPreparation.number 18044366873033789948

MojoGrimoire.Elab.BlockPreparation.numbers 10001434706540435192

MojoGrimoire.Elab.BlockPreparation.number_eq 11584992886991337851

MojoGrimoire.Elab.BlockPreparation.numbers_eq 7039202400455502238

MojoGrimoire.Elab.BlockPreparation.named 16992694569375393280

MojoGrimoire.Elab.BlockPreparation.namedTemps_eq_named 7756491064145164985
```
