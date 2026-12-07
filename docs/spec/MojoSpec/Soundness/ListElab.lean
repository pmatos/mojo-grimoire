import VersoManual
import MojoGrimoire.Soundness.ListElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction and list locals" =>

:::moduleDocs (fingerprint := "7653244614179325536")
:::

A list of `Int`s or `Bool`s needs no destruction, so a list declaration, like a scalar one, owns no slot that a drop destroys, and its literal of scalar elements, which makes no call that returns a reference and keeps its elements, is itself once its implicit operations are made explicit. So is every function of the fragment whose locals have source names, and every source program of them. A hidden temporary, recognizable by its reserved name, can own a slot even at scalar type, so the theorems about functions and programs state that their bodies declare no such slot.

:::readable MojoGrimoire.Soundness.tempExpr_listLiteral MojoGrimoire.Soundness.elabExpr_listLiteral (fingerprint := "863816348667169485")
Naming temporary origins preserves a literal of scalar elements, and, with no owned slot to destroy, so does making its implicit operations explicit, for a literal of a list type.
:::

:::readable MojoGrimoire.Soundness.tempStmt_list MojoGrimoire.Soundness.tempBlock_list (fingerprint := "4412851758967930818")
Naming temporary origins preserves every statement and block of the fragment, and introduces no declaration.
:::

:::readable MojoGrimoire.Soundness.elabStmt_list MojoGrimoire.Soundness.elabBlock_list (fingerprint := "15059897566223192623")
In a program of the fragment, with no owned slot to destroy, making the implicit operations of a statement or a block of the fragment explicit keeps it, even as the declarations change the environment of what follows.
:::

:::readable MojoGrimoire.Soundness.ownedParams_scalar (fingerprint := "1500976515043874365")
Scalar parameters own no slot that a drop destroys.
:::

:::readable MojoGrimoire.Soundness.elabFun_list MojoGrimoire.Soundness.elabProgram_list (fingerprint := "13974347498817240497")
A function of the fragment with scalar parameters and a body that declares no destructor-owned slot is itself once its implicit operations are made explicit, whatever its name, result and origin, and so is a program of the fragment whose bodies declare none, in every declaration order.
:::
