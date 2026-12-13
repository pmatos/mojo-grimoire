import VersoManual
import MojoGrimoire.Soundness.ScalarProgram
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of the fragment" =>

:::moduleDocs
:::

A call in a function body of a program of the fragment of struct parameters runs no code of a struct, or constructs one. A call that runs none runs one of the program's functions, or, for a call of `len` when none has that name, the standard library's `len`. A function takes `Int` and `Bool` parameters, passed `read`, `var` or `mut`, and `read` struct parameters, and gives back a value of its result type, `None`, an `Int` or a `Bool`, never a reference.

:::readable MojoGrimoire.Soundness.ScalarCalleeAt MojoGrimoire.Soundness.RootParam
For an ordinary call, the declaration determines the parameter list and has no reference result. The parameter rule determines which modes and types are available. The rule for mutable scalar roots includes read-only struct parameters.
:::

:::readable MojoGrimoire.Soundness.ScalarCallee MojoGrimoire.Soundness.ScalarCallee.noOut
*Definition: the callee of a call.* The function that a call of `f` runs is one that the program declares under the name `f`, with scalar and struct parameters and no origin. The call runs no code of a struct, so no struct has the name `f`, and the call constructs nothing. Its parameters are none of them `out`.
:::

:::readable MojoGrimoire.Soundness.callsFreeArgs_eq_all MojoGrimoire.Soundness.callsFreeArgs_mem MojoGrimoire.Soundness.callsFree_call
The calls of a list of expressions run no code of a struct exactly when those of each expression run none. When the calls of a call run no code of a struct, neither does the call itself, nor the calls in any of its arguments.
:::

:::readable MojoGrimoire.Soundness.findStruct_free MojoGrimoire.Soundness.methodStruct_free MojoGrimoire.Soundness.findCallee_mem MojoGrimoire.Soundness.callSig_ok MojoGrimoire.Soundness.callSig_error MojoGrimoire.Soundness.callSig_of_found
A call that runs no code of a struct names no struct, and, when it names a method `S.m`, the program declares no struct `S`. The function that such a call names is then one of the program's functions, and finding the function determines the call's signature. Such a call whose signature is not found runs no function of the program.
:::

:::readable MojoGrimoire.Soundness.lateGetter_free MojoGrimoire.Soundness.OpFunctions.callee
No getter of a struct is read late through a call that runs no code of a struct. In a program of the fragment of struct parameters, every function that such a call names is its callee in the sense above.
:::

:::readable MojoGrimoire.Soundness.OpFunctions.signature MojoGrimoire.Soundness.OpFunctions.result
The signature of such a call is that of its callee, and what a function gives back is `None`, an `Int` or a `Bool`.
:::

:::readable MojoGrimoire.Soundness.passedByValue_scalar MojoGrimoire.Soundness.passedByValue_byValue
A scalar parameter is passed by value unless it is `mut`.
:::

```pins
MojoGrimoire.Soundness.ScalarCallee 6618116948203098615

MojoGrimoire.Soundness.ScalarCallee.noOut 14987248061178098651

MojoGrimoire.Soundness.callsFreeArgs_eq_all 6271853966502643693

MojoGrimoire.Soundness.callsFreeArgs_mem 663751099342928979

MojoGrimoire.Soundness.callsFree_call 4580851995958273223

MojoGrimoire.Soundness.findStruct_free 11642784341752847759

MojoGrimoire.Soundness.methodStruct_free 8246649916557095061

MojoGrimoire.Soundness.findCallee_mem 897052287660028411

MojoGrimoire.Soundness.callSig_ok 7881477897154735857

MojoGrimoire.Soundness.callSig_error 2131350595390468369

MojoGrimoire.Soundness.lateGetter_free 2795340606487522961

MojoGrimoire.Soundness.OpFunctions.callee 8590701528313480515

MojoGrimoire.Soundness.OpFunctions.signature 5656991954102057647

MojoGrimoire.Soundness.OpFunctions.result 4286117441869904839

MojoGrimoire.Soundness.passedByValue_scalar 7700769420597613546

MojoGrimoire.Soundness.passedByValue_byValue 5220646111798974943

MojoGrimoire.Soundness.callSig_of_found 152970506999010983

MojoGrimoire.Soundness.ScalarCalleeAt 7006731018947167442

MojoGrimoire.Soundness.RootParam 13664343873711788763
```
