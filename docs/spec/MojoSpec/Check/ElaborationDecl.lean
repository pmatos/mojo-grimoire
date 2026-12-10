import VersoManual
import MojoGrimoire.Check.ElaborationDecl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations after elaboration" =>

:::moduleDocs (fingerprint := "792589153285584600")
:::

:::readable MojoGrimoire.Check.DeclPreservation.findStruct_eq MojoGrimoire.Check.DeclPreservation.findFun_eq MojoGrimoire.Check.DeclPreservation.findMethod_eq MojoGrimoire.Check.DeclPreservation.fieldTy_eq MojoGrimoire.Check.DeclPreservation.declaresDestructor_eq (fingerprint := "11725465161100178796")
Name lookup selects the same struct, function, or method in a program and in its explicit form, where only the bodies differ. Field types remain identical. Both forms recognize the same destructor spellings in the same declarations.
:::

:::readable MojoGrimoire.Check.DeclPreservation.validTy_eq MojoGrimoire.Check.DeclPreservation.declarableTy_eq MojoGrimoire.Check.DeclPreservation.typeNameError_eq MojoGrimoire.Check.DeclPreservation.typeError_eq MojoGrimoire.Check.DeclPreservation.rejectTypeName_eq MojoGrimoire.Check.DeclPreservation.copyingOf_eq MojoGrimoire.Check.DeclPreservation.byValueIn_eq (fingerprint := "18182128475439085369")
Validation assigns the same type validity, the same error to a name in a type and to a type that no value may have, rejects a declared type that names no type alike, gives the same copy policy to all scalar, struct, list and array types, and uses the same types by value, in a program and in its explicit form, which keeps every struct with whether it is register-passable.
:::

:::readable MojoGrimoire.Check.DeclPreservation.elabFun_swap MojoGrimoire.Check.DeclPreservation.reflectedSig_eq MojoGrimoire.Check.DeclPreservation.callSig_eq MojoGrimoire.Check.DeclPreservation.methodSig_eq MojoGrimoire.Check.DeclPreservation.lateGetter_eq (fingerprint := "12190158268181725734")
Calls produce the same signature or the same resolution error. This covers explicit and fieldwise initializers, reflected operator arguments, method overloads, and copy methods. Both programs defer the same getters.
:::

:::readable MojoGrimoire.Check.DeclPreservation.successors_eq MojoGrimoire.Check.DeclPreservation.reach_eq MojoGrimoire.Check.DeclPreservation.rejectedCycle_eq (fingerprint := "9338189007210199993")
Every field edge in a struct has the same destination. The bounded graph walk gives the same reached names or exhaustion result with any starting frontier and fuel. Recursive layout diagnostics therefore agree.
:::

:::readable MojoGrimoire.Check.DeclPreservation.checkFieldNames_eq MojoGrimoire.Check.DeclPreservation.checkTrivialDestructor_eq MojoGrimoire.Check.DeclPreservation.trivialMisfit_eq MojoGrimoire.Check.DeclPreservation.repeatedFieldwise_eq MojoGrimoire.Check.DeclPreservation.checkSignature_eq MojoGrimoire.Check.DeclPreservation.checkSignature_prog_eq MojoGrimoire.Check.DeclPreservation.map_filter_elabFun MojoGrimoire.Check.DeclPreservation.repeatedInit_eq MojoGrimoire.Check.DeclPreservation.checkFunctionName_eq MojoGrimoire.Check.DeclPreservation.checkFieldDecls_eq MojoGrimoire.Check.DeclPreservation.checkCopying_eq MojoGrimoire.Check.DeclPreservation.checkCopyField_eq MojoGrimoire.Check.DeclPreservation.checkInitShape_elabFun MojoGrimoire.Check.DeclPreservation.forIn_prog_eq MojoGrimoire.Check.DeclPreservation.forIn_map_elab MojoGrimoire.Check.DeclPreservation.checkInitList_prog_eq MojoGrimoire.Check.DeclPreservation.checkInitList_elabFun MojoGrimoire.Check.DeclPreservation.checkInitDecls_eq (fingerprint := "2948845674034689513")
Checking parameter and field declarations, active or replaced fieldwise initializers, and synthesized copy initializers produces the same verdict. This includes duplicate field or method names, repeated initializer signatures, and invalid copy policies. So do the two rules of `TrivialRegisterPassable`, a destructor and a field that is not register-passable. So does the check of every initializer's signature and shape, before the fieldwise repeat, and the clash of a field named copy with the method a copyable struct has: making ownership explicit changes only bodies, not names, parameters or results, and a loop over a list agrees when its bodies do at every state.
:::

:::readable MojoGrimoire.Check.DeclPreservation.completeMembers_eq MojoGrimoire.Check.DeclPreservation.defaultMembers_eq MojoGrimoire.Check.DeclPreservation.completeOrder_eq MojoGrimoire.Check.DeclPreservation.declOrder_eq (fingerprint := "17593765596732934102")
Making ownership explicit preserves the validity of recorded declaration and member ordering. A complete order is reused. For empty or malformed metadata, both programs choose the same fallback with every struct and function.
:::

:::readable MojoGrimoire.Check.DeclPreservation.delCount_eq MojoGrimoire.Check.DeclPreservation.resolveStruct_eq MojoGrimoire.Check.DeclPreservation.resolveReached_eq MojoGrimoire.Check.DeclPreservation.resolveParams_eq MojoGrimoire.Check.DeclPreservation.resolveSignature_eq (fingerprint := "8412232845608958941")
Making ownership explicit keeps the number of a struct's `__del__` methods, and recursive struct resolution gives the exact same located rejection or the same ordered list of started declarations. The theorem covers every fuel, starting stack and set of already started structs. Resolving the struct that a signature reaches, the structs that a list of parameters reaches, and then a signature's parameters and result, gives the same verdict and the same started declarations.
:::
