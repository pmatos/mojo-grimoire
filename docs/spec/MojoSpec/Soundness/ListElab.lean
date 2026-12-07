import VersoManual
import MojoGrimoire.Soundness.ListElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction and list locals" =>

:::moduleDocs (fingerprint := "8976013979632434226")
:::

A list of `Int`s or `Bool`s needs no destruction, so a list declaration, like a scalar one, owns no slot that a drop destroys, and its literal of scalar elements, which makes no call that returns a reference and keeps its elements, is itself once its implicit operations are made explicit. So is every function of the fragment whose locals have source names and whose calls run no code of a struct, and every source program of them, whose structs the fragment leaves as they are. A hidden temporary, recognizable by its reserved name, can own a slot even at scalar type, so the theorems about functions and programs state that their bodies declare no such slot.

:::readable MojoGrimoire.Soundness.tempExpr_listLiteral MojoGrimoire.Soundness.elabExpr_listLiteral (fingerprint := "9866664740449926376")
In a program of the fragment, naming temporary origins preserves a literal of scalar elements none of whose calls runs code of a struct, and, with no owned slot to destroy, so does making its implicit operations explicit, for a literal of a list type.
:::

:::readable MojoGrimoire.Soundness.tempStmt_list MojoGrimoire.Soundness.tempBlock_list (fingerprint := "17903320392333483863")
In a program of the fragment, naming temporary origins preserves every statement and block of the fragment none of whose calls runs code of a struct, and introduces no declaration.
:::

:::readable MojoGrimoire.Soundness.elabStmt_list MojoGrimoire.Soundness.elabBlock_list (fingerprint := "14347316346291327611")
In a program of the fragment, with no owned slot to destroy, making the implicit operations of a statement or a block of the fragment, none of whose calls runs code of a struct, explicit keeps it, even as the declarations change the environment of what follows.
:::

:::readable MojoGrimoire.Soundness.ownedParams_scalar (fingerprint := "1500976515043874365")
Scalar parameters own no slot that a drop destroys.
:::

:::readable MojoGrimoire.Soundness.elabFun_list MojoGrimoire.Soundness.elabProgram_list (fingerprint := "4079722822520041327")
A function of the fragment with scalar parameters and a body that runs no code of a struct and declares no destructor-owned slot is itself once its implicit operations are made explicit, whatever its name, result and origin, and so is a program of the fragment whose bodies declare none, in every declaration order: the fragment leaves its structs as they are.
:::
