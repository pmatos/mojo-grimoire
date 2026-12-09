import VersoManual
import MojoGrimoire.Soundness.ListElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction and list locals" =>

:::moduleDocs
:::

A list of `Int`s or `Bool`s needs no destruction, so a list declaration, like a scalar one, owns no slot that a drop destroys, and its literal of scalar elements, which makes no call that returns a reference and keeps its elements, is itself once its implicit operations are made explicit. So is every statement of the fragment of struct parameters, whose field reads and constructions keep their form, every function of that fragment whose locals have source names, and every source program of them, whose structs the fragment leaves as they are. A struct parameter is `read`, so it owns no slot either. A hidden temporary, recognizable by its reserved name, can own a slot even at scalar type, so the theorems about functions and programs state that their bodies declare no such slot.

:::readable MojoGrimoire.Soundness.tempExpr_listLiteral MojoGrimoire.Soundness.elabExpr_listLiteral
In a program of the fragment of struct parameters, naming temporary origins preserves a literal whose elements are expressions of the fragment, and, with no owned slot to destroy, so does making its implicit operations explicit, for a literal of a list type.
:::

:::readable MojoGrimoire.Soundness.tempStmt_struct MojoGrimoire.Soundness.tempBlock_struct
In a program of the fragment of struct parameters, naming temporary origins preserves every statement and block of the fragment, and introduces no declaration.
:::

:::readable MojoGrimoire.Soundness.elabStmt_struct MojoGrimoire.Soundness.elabBlock_struct
In a program of the fragment of struct parameters, with no owned slot to destroy, making the implicit operations of a statement or a block of the fragment explicit keeps it, even as the declarations change the environment of what follows.
:::

:::readable MojoGrimoire.Soundness.ownedParams_struct
Scalar parameters and struct parameters own no slot that a drop destroys.
:::

:::readable MojoGrimoire.Soundness.elabFun_struct MojoGrimoire.Soundness.elabProgram_struct
A function with scalar and struct parameters and a body of the fragment that declares no destructor-owned slot is itself once its implicit operations are made explicit, whatever its name, result and origin, and so is a program of the fragment whose bodies declare none, in every declaration order: the fragment leaves its structs as they are.
:::

```pins
MojoGrimoire.Soundness.tempExpr_listLiteral 2397167663578078497

MojoGrimoire.Soundness.elabExpr_listLiteral 639641807603387674

MojoGrimoire.Soundness.tempStmt_struct 9533590846896582968

MojoGrimoire.Soundness.tempBlock_struct 16601898963173439995

MojoGrimoire.Soundness.elabStmt_struct 12196159431188789560

MojoGrimoire.Soundness.elabBlock_struct 1659270773968467159

MojoGrimoire.Soundness.ownedParams_struct 7635423186937608298

MojoGrimoire.Soundness.elabFun_struct 5225576661031937652

MojoGrimoire.Soundness.elabProgram_struct 5781520403375928880
```
