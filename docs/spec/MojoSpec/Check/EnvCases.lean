import VersoManual
import MojoGrimoire.Check.EnvCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the tables of a program say, case by case" =>

:::moduleDocs (fingerprint := "5702314606600574592")
:::

Validation reads the tables of a program: the parameters a call passes by value, the signature a call finds, the callees that read a getter late, the structs and fields declared under a name, and the structs with a destructor. Each fact below states one case of those tables.
A type that a variable may have also names no struct that the program does
not declare, and two programs that declare the same struct names give a
type the same unknown names and the same errors of its names.

:::readable MojoGrimoire.Check.passedByValue_owned MojoGrimoire.Check.passedByValue_mutable MojoGrimoire.Check.passedByValue_read MojoGrimoire.Check.byValueIn_scalar MojoGrimoire.Check.byValueIn_struct (fingerprint := "531790217792852972")
A parameter taken `var` is passed by value, and one taken `mut` by reference; one taken `read` is passed by value when its type is. An `Int`, a `Bool` and `None` are passed by value, and a struct exactly when it is register passable.
:::

:::readable MojoGrimoire.Check.callSig_fieldwise MojoGrimoire.Check.funSig_origin MojoGrimoire.Check.funSig_generic MojoGrimoire.Check.funSig_result MojoGrimoire.Check.funSig_body MojoGrimoire.Check.funSig_of_noOut MojoGrimoire.Check.resultOut_none (fingerprint := "9775251967696104238")
A call of a `@fieldwise_init` struct that declares no `__init__` calls its fieldwise initializer, which takes each field `var` and gives the struct. The signature of a function has its origin and result, and is not generic. A function whose `out` parameter other than `self` is its result has no origin and returns that parameter's type; a function without one has neither fact, and its `out` parameter is absent.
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

:::readable MojoGrimoire.Check.unknownTyName_eq_none_of_declarable (fingerprint := "11935331692123105242")
*Fact: a declared type names its declarations.* A type that a variable may
have names no struct that the program does not declare: no name in it is
left without a declaration.
:::

:::readable MojoGrimoire.Check.unknownTyName_names MojoGrimoire.Check.typeNameError_names MojoGrimoire.Check.typeError_names (fingerprint := "9503049674606349435")
*Fact: two programs that declare the same struct names name the same
declarations.* A type that names no declaration in one names none in the
other, and the error of a name in a type, and of a type that no value may
have, is the same in both.
:::
