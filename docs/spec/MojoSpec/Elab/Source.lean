import VersoManual
import MojoGrimoire.Elab.Source
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Making ownership explicit in source programs" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.elaborateSource
The ownership rules insert a destruction at each lifetime end and give stored temporaries explicit names.
:::

:::readable MojoGrimoire.Elab.stripPlace_source MojoGrimoire.Elab.stripExpr_source MojoGrimoire.Elab.stripExprs_source
Erasure preserves a source expression, each of its operands, and every index nested in a source place.
:::

:::readable MojoGrimoire.Elab.mapOption_eq_self_of_all MojoGrimoire.Elab.mapList_eq_self_of_all
An operation that fixes each admitted item fixes an optional item and a list of admitted items when mapped over them.
:::

:::readable MojoGrimoire.Elab.stripStmt_source MojoGrimoire.Elab.stripBlock_source
Each source statement survives erasure as a single statement. Erasing a block of source statements therefore preserves its entire sequence, including both branches of each conditional and the body of each loop.
:::

:::readable MojoGrimoire.Elab.stripFun_source MojoGrimoire.Elab.stripStruct_source
Erasure preserves the body of a source function and every member body of a source struct. Earlier initializers retained for diagnostics keep their original bodies.
:::

:::readable MojoGrimoire.Elab.deathsAmong_source MojoGrimoire.Elab.bareElement_source MojoGrimoire.Elab.lateDeaths_source MojoGrimoire.Elab.bareTarget_source MojoGrimoire.Elab.lateDeathsOf_source MojoGrimoire.Elab.unmade_source_expr MojoGrimoire.Elab.unmade_source
No variable of a source program dies among the operands of an operation or in the target of an assignment, and every copy that the program writes is made.
:::

:::readable MojoGrimoire.Elab.unmovePlace_source MojoGrimoire.Elab.unmoveExpr_source MojoGrimoire.Elab.unmoveExprs_source MojoGrimoire.Elab.unmoveStmt_source MojoGrimoire.Elab.unmoveBlock_source MojoGrimoire.Elab.unmoveProgram_source
A source program has no moves, so writing its moves as transfers leaves it as it is.
:::

:::readable MojoGrimoire.Elab.stripProgram_elaborateSource
Adding the ownership operations once and then erasing them recovers the original source program exactly. This equation holds for every source program, including ill-typed programs.
:::

```pins
MojoGrimoire.Elab.elaborateSource 9130176072611019959

MojoGrimoire.Elab.stripPlace_source 9484925345207618679

MojoGrimoire.Elab.stripExpr_source 3459674714585543408

MojoGrimoire.Elab.stripExprs_source 8951045831134248933

MojoGrimoire.Elab.mapOption_eq_self_of_all 18385238419571871104

MojoGrimoire.Elab.mapList_eq_self_of_all 18071518224951357106

MojoGrimoire.Elab.stripStmt_source 13080420361691155629

MojoGrimoire.Elab.stripBlock_source 17390747924430773930

MojoGrimoire.Elab.stripFun_source 15789995188468153836

MojoGrimoire.Elab.stripStruct_source 13941743397186116676

MojoGrimoire.Elab.stripProgram_elaborateSource 11711478401752280478

MojoGrimoire.Elab.unmovePlace_source 15551357844889553675

MojoGrimoire.Elab.unmoveExpr_source 12367571449283260625

MojoGrimoire.Elab.unmoveExprs_source 6541848890573959139

MojoGrimoire.Elab.unmoveStmt_source 8977532502112911822

MojoGrimoire.Elab.unmoveBlock_source 9672298512596596611

MojoGrimoire.Elab.unmoveProgram_source 15951108271637826212

MojoGrimoire.Elab.deathsAmong_source 13320550728763976012

MojoGrimoire.Elab.bareElement_source 13659406182408819185

MojoGrimoire.Elab.lateDeaths_source 14334856399703012238

MojoGrimoire.Elab.bareTarget_source 9450434572586809161

MojoGrimoire.Elab.lateDeathsOf_source 12854517008616063513

MojoGrimoire.Elab.unmade_source_expr 15586218739253637259

MojoGrimoire.Elab.unmade_source 2521359431002320449
```
