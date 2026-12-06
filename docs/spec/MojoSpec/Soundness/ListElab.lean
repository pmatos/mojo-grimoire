import VersoManual
import MojoGrimoire.Soundness.ListElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Elaborating list locals" =>

:::moduleDocs (fingerprint := "11249751830286081398")
:::

A list of `Int`s or `Bool`s needs no destruction, so a list declaration, like a scalar one, owns no slot that a drop destroys, and its literal of scalar elements, which makes no call that returns a reference and keeps its elements, is itself once its implicit operations are made explicit. So is every function of the fragment, and every program of them.

:::readable MojoGrimoire.Soundness.tempExpr_listLiteral MojoGrimoire.Soundness.elabExpr_listLiteral (fingerprint := "863816348667169485")
Naming temporary origins preserves a literal of scalar elements, and, with no owned slot to destroy, so does making its implicit operations explicit, for a literal of a list type.
:::

:::readable MojoGrimoire.Soundness.listStmt_decl (fingerprint := "4936090966585354457")
A declaration of the fragment declares a list variable from a literal of its type `List[u]`, with `u` an `Int` or a `Bool`, of scalar elements that avoid the list variables, or a scalar that is no list variable, whose initializer, if any, is a scalar expression that avoids them.
:::

:::readable MojoGrimoire.Soundness.tempStmt_list MojoGrimoire.Soundness.tempBlock_list (fingerprint := "6677953920808794285")
Naming temporary origins preserves every statement and block of the fragment, and introduces no declaration.
:::

:::readable MojoGrimoire.Soundness.elabStmt_list MojoGrimoire.Soundness.elabBlock_list (fingerprint := "17228803714317896464")
In a program of the fragment, with no owned slot to destroy, making the implicit operations of a statement or a block of the fragment explicit keeps it, even as the declarations change the environment of what follows.
:::

:::readable MojoGrimoire.Soundness.ownedParams_scalar (fingerprint := "1500976515043874365")
Scalar parameters own no slot that a drop destroys.
:::

:::readable MojoGrimoire.Soundness.elabFun_list MojoGrimoire.Soundness.elabProgram_list (fingerprint := "17056185961419708949")
A function of the fragment with scalar parameters and a body that declares no destructor-owned slot is itself once its implicit operations are made explicit, whatever its name, result and origin, and so is a program of the fragment whose bodies declare none, in every declaration order.
:::
