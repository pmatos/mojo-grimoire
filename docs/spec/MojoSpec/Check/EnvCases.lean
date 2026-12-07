import VersoManual
import MojoGrimoire.Check.EnvCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the tables of a program say, case by case" =>

:::moduleDocs (fingerprint := "10583214654519129837")
:::

Validation reads the tables of a program: the parameters a call passes by value, the signature a call finds, the callees that read a getter late, the structs and fields declared under a name, and the structs with a destructor. Each fact below states one case of those tables.

:::readable MojoGrimoire.Check.passedByValue_owned MojoGrimoire.Check.passedByValue_mutable MojoGrimoire.Check.passedByValue_read MojoGrimoire.Check.byValueIn_scalar MojoGrimoire.Check.byValueIn_struct (fingerprint := "531790217792852972")
A parameter taken `var` is passed by value, and one taken `mut` by reference; one taken `read` is passed by value when its type is. An `Int`, a `Bool` and `None` are passed by value, and a struct exactly when it is register passable.
:::

:::readable MojoGrimoire.Check.callSig_fieldwise MojoGrimoire.Check.funSig_origin MojoGrimoire.Check.funSig_generic MojoGrimoire.Check.funSig_result (fingerprint := "10669246975466162346")
A call of a `@fieldwise_init` struct that declares no `__init__` calls its fieldwise initializer, which takes each field `var` and gives the struct. The signature of a function has its origin and result, and is not generic.
:::

:::readable MojoGrimoire.Check.lateGetter_of_none (fingerprint := "4041033668826296148")
A callee that names no method reads no getter late.
:::

:::readable MojoGrimoire.Check.deinit_of_declaresDestructor (fingerprint := "12907633650359027432")
A struct that declares no destructor has no `__deinit__`.
:::

:::readable MojoGrimoire.Check.fieldOf_found MojoGrimoire.Check.fieldOf_ok (fingerprint := "7439879062702644561")
A field that a struct of the program declares has its declared type, and only such a field has a type.
:::

:::readable MojoGrimoire.Check.findStruct_some MojoGrimoire.Check.fieldTy_some (fingerprint := "9959321767768951529")
A struct that a name finds is one of the program's structs, and has that name. A field has a type exactly when the first declared field of its name has that type.
:::
