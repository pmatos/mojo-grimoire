import VersoManual
import MojoGrimoire.Check.EnvCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the tables of a program say, case by case" =>

:::moduleDocs
:::

Validation reads the tables of a program: the parameters a call passes by value, the signature a call finds, the callees that read a getter late, the structs and fields declared under a name, and the structs with a destructor. Each fact below states one case of those tables.
A type that a variable may have also names no struct that the program does
not declare, and two programs that declare the same struct names give a
type the same unknown names and the same errors of its names.

:::readable MojoGrimoire.Check.passedByValue_owned MojoGrimoire.Check.passedByValue_mutable MojoGrimoire.Check.passedByValue_read MojoGrimoire.Check.byValueIn_scalar MojoGrimoire.Check.byValueIn_struct
A parameter taken `var` is passed by value, and one taken `mut` by reference; one taken `read` is passed by value when its type is. An `Int`, a `Bool` and `None` are passed by value, and a struct exactly when it is register passable.
:::

:::readable MojoGrimoire.Check.callSig_fieldwise MojoGrimoire.Check.funSig_origin MojoGrimoire.Check.funSig_generic MojoGrimoire.Check.funSig_result MojoGrimoire.Check.funSig_body MojoGrimoire.Check.funSig_of_noOut MojoGrimoire.Check.funSig_params_noOut MojoGrimoire.Check.resultOut_none
A call of a `@fieldwise_init` struct that declares no `__init__` calls its fieldwise initializer, which takes each field `var` and gives the struct. The signature of a function has its origin and result, and is not generic. A function whose `out` parameter other than `self` is its result has no origin and returns that parameter's type; a function without one retains its declared origin and result. An ordinary function with no `out` parameter also retains every declared parameter in order.
:::

:::readable MojoGrimoire.Check.lateGetter_of_none
A callee that names no method reads no getter late.
:::

:::readable MojoGrimoire.Check.deinit_of_declaresDestructor
A struct that declares no destructor has no `__deinit__`.
:::

:::readable MojoGrimoire.Check.fieldOf_found MojoGrimoire.Check.fieldOf_ok
A field that a struct of the program declares has its declared type, and only such a field has a type.
:::

:::readable MojoGrimoire.Check.findStruct_some MojoGrimoire.Check.fieldTy_some
A struct that a name finds is one of the program's structs, and has that name. A field has a type exactly when the first declared field of its name has that type.
:::

:::readable MojoGrimoire.Check.unknownTyName_eq_none_of_declarable MojoGrimoire.Check.validParams_iff MojoGrimoire.Check.unknownParamsName_eq_none_iff
*Fact: a declared type names its declarations.* A type that a variable may
have names no struct that the program does not declare: no name in it is
left without a declaration. The parameters of a function type are valid,
and name no unknown struct, exactly when the type of each of them is so.
:::

:::readable MojoGrimoire.Check.unknownTyName_names MojoGrimoire.Check.validParams_congr MojoGrimoire.Check.unknownParamsName_congr MojoGrimoire.Check.typeNameError_names MojoGrimoire.Check.typeError_names
*Fact: two programs that declare the same struct names name the same
declarations.* A type that names no declaration in one names none in the
other, and the error of a name in a type, and of a type that no value may
have, is the same in both; so are the validity of the parameters of a
function type, and the unknown struct they name, when their types are.
:::

```pins
MojoGrimoire.Check.passedByValue_owned 16616343560131818283

MojoGrimoire.Check.passedByValue_mutable 1625364388580644066

MojoGrimoire.Check.passedByValue_read 360934053014778974

MojoGrimoire.Check.byValueIn_scalar 3522025589090862558

MojoGrimoire.Check.byValueIn_struct 4129988720378752653

MojoGrimoire.Check.callSig_fieldwise 4184987964941501117

MojoGrimoire.Check.funSig_origin 15419803352323234080

MojoGrimoire.Check.funSig_generic 18410840905668906814

MojoGrimoire.Check.funSig_result 679701866512005223

MojoGrimoire.Check.funSig_body 12405815425573949868

MojoGrimoire.Check.funSig_of_noOut 4682362572789935460

MojoGrimoire.Check.resultOut_none 1854547472072293876

MojoGrimoire.Check.lateGetter_of_none 4041033668826296148

MojoGrimoire.Check.deinit_of_declaresDestructor 12907633650359027432

MojoGrimoire.Check.fieldOf_found 5897167367573763358

MojoGrimoire.Check.fieldOf_ok 12971226285924681572

MojoGrimoire.Check.findStruct_some 6435706933545023260

MojoGrimoire.Check.fieldTy_some 8708694048946239350

MojoGrimoire.Check.unknownTyName_eq_none_of_declarable 11935331692123105242

MojoGrimoire.Check.unknownTyName_names 9512638405759488781

MojoGrimoire.Check.typeNameError_names 11872443764610595934

MojoGrimoire.Check.typeError_names 17096843823170865828

MojoGrimoire.Check.funSig_params_noOut 3094455989727706973

MojoGrimoire.Check.validParams_iff 1196217237539420986

MojoGrimoire.Check.unknownParamsName_eq_none_iff 3902608430078375167

MojoGrimoire.Check.validParams_congr 9902158488096651967

MojoGrimoire.Check.unknownParamsName_congr 1369827457888645172
```
