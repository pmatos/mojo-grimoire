import VersoManual
import MojoGrimoire.Soundness.ListElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction and list locals" =>

:::moduleDocs
:::

A list of `Int`s or `Bool`s needs no destruction, so a list declaration, like a scalar one, owns no slot that a drop destroys, and its literal of scalar elements, which makes no call that returns a reference and keeps its elements, is itself once its implicit operations are made explicit. So is every statement of the fragment of struct parameters where every list name in scope has a list type of `Int`s or `Bool`s, whose field reads and constructions keep their form, every function of that fragment whose locals have source names, and every source program of them, whose structs the fragment leaves as they are. A struct parameter is `read`, so it owns no slot either. A hidden temporary, recognizable by its reserved name, can own a slot even at scalar type, so the theorems about functions and programs state that their bodies declare no such slot.

:::readable MojoGrimoire.Soundness.tempStmt_struct MojoGrimoire.Soundness.tempBlock_struct
In a program of the fragment of struct parameters, where every list name in scope has a list type of `Int`s or `Bool`s, naming temporary origins preserves every statement and block of the fragment, and introduces no declaration.
:::

:::readable MojoGrimoire.Soundness.scanStmt_parts_nil MojoGrimoire.Soundness.elabStmt_struct MojoGrimoire.Soundness.elabBlock_struct
A statement or a block of the fragment assigns no proper part of a variable, so it gathers no assigned part whose replaced value would die early. In a program of the fragment of struct parameters, with no owned slot to destroy and every list name in scope of a list type of `Int`s or `Bool`s, making the implicit operations of a statement or a block of the fragment explicit keeps it, even as the declarations change the environment of what follows.
:::

:::readable MojoGrimoire.Soundness.ownedParams_struct
Scalar parameters and struct parameters own no slot that a drop destroys.
:::

:::readable MojoGrimoire.Soundness.elabFun_struct MojoGrimoire.Soundness.elabProgram_struct
A function with scalar and struct parameters, none named like one of its list locals, and a body of the fragment that declares no destructor-owned slot is itself once its implicit operations are made explicit, whatever its name, result and origin, and so is a program of the fragment whose bodies declare none, in every declaration order: the fragment leaves its structs as they are.
:::

:::readable MojoGrimoire.Soundness.ListLocalTypes.afterStmt
Every list name in scope has a scalar list type after a statement. A new list declaration supplies that type and other statements preserve the list locals already in scope.
:::

```pins
MojoGrimoire.Soundness.tempStmt_struct 14323899422018616481

MojoGrimoire.Soundness.tempBlock_struct 13733302649683552614

MojoGrimoire.Soundness.elabStmt_struct 16858615270237565714

MojoGrimoire.Soundness.elabBlock_struct 11029701462179331155

MojoGrimoire.Soundness.ownedParams_struct 7635423186937608298

MojoGrimoire.Soundness.elabFun_struct 14716704664909429950

MojoGrimoire.Soundness.elabProgram_struct 5781520403375928880

MojoGrimoire.Soundness.scanStmt_parts_nil 14030387965220356557

MojoGrimoire.Soundness.ListLocalTypes.afterStmt 7582323382138607373
```
