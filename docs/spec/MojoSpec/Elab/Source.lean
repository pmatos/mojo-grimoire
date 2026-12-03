import VersoManual
import MojoGrimoire.Elab.Source
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "One elaboration of a source program" =>

:::moduleDocs (fingerprint := "13213535121365104044")
:::

:::readable MojoGrimoire.Elab.elaborateSource (fingerprint := "13391103738982160661")
Elaborating a source program produces an elaborated program containing all the drops and temporary operations inserted by the elaborator.
:::

:::readable MojoGrimoire.Elab.stripPlace_source MojoGrimoire.Elab.stripExpr_source MojoGrimoire.Elab.stripExprs_source (fingerprint := "9938894298285800718")
Erasure preserves a source expression, each of its operands, and every index nested in a source place.
:::

:::readable MojoGrimoire.Elab.mapOption_eq_self_of_all MojoGrimoire.Elab.mapList_eq_self_of_all (fingerprint := "2036116782605782257")
An operation that fixes each admitted item fixes an optional item and a list of admitted items when mapped over them.
:::

:::readable MojoGrimoire.Elab.stripStmt_source MojoGrimoire.Elab.stripBlock_source (fingerprint := "1399597643192435784")
Each source statement survives erasure as a single statement. Erasing a block of source statements therefore preserves its entire sequence, including both branches of each conditional and the body of each loop.
:::

:::readable MojoGrimoire.Elab.stripFun_source MojoGrimoire.Elab.stripStruct_source (fingerprint := "7410057690001630155")
Erasure preserves the body of a source function and every member body of a source struct. Earlier initializers retained for diagnostics keep their original bodies.
:::

:::readable MojoGrimoire.Elab.stripProgram_elaborateSource (fingerprint := "11711478401752280478")
Erasing the inserted ownership operations from a single elaboration recovers the exact input source program. This equation holds for every source program, including ill-typed programs. The checker addresses the separate question of whether an inserted ownership operation is legal.
:::
