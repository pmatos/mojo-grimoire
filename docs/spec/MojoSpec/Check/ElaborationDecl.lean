import VersoManual
import MojoGrimoire.Check.ElaborationDecl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations after elaboration" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.DeclPreservation.findStruct_eq MojoGrimoire.Check.DeclPreservation.findFun_eq MojoGrimoire.Check.DeclPreservation.findMethod_eq MojoGrimoire.Check.DeclPreservation.fieldTy_eq MojoGrimoire.Check.DeclPreservation.declaresDestructor_eq
Name lookup selects the same struct, function, or method in a program and in its explicit form, where only the bodies differ. Field types remain identical. Both forms recognize the same destructor spellings in the same declarations.
:::

:::readable MojoGrimoire.Check.DeclPreservation.validTy_eq MojoGrimoire.Check.DeclPreservation.declarableTy_eq MojoGrimoire.Check.DeclPreservation.typeNameError_eq MojoGrimoire.Check.DeclPreservation.typeError_eq MojoGrimoire.Check.DeclPreservation.rejectTypeName_eq MojoGrimoire.Check.DeclPreservation.copyingOf_eq MojoGrimoire.Check.DeclPreservation.byValueIn_eq MojoGrimoire.Check.DeclPreservation.registerOrigin_eq
Validation assigns the same type validity, the same error to a name in a type and to a type that no value may have, rejects a declared type that names no type alike, gives the same copy policy to all scalar, struct, list and array types, and uses the same types by value, in a program and in its explicit form, which keeps every struct's declared traits. The same parameters
therefore fail the restriction on register-passable origins after all
names resolve.
:::

:::readable MojoGrimoire.Check.DeclPreservation.elabFun_swap MojoGrimoire.Check.DeclPreservation.reflectedSig_eq MojoGrimoire.Check.DeclPreservation.callSig_eq MojoGrimoire.Check.DeclPreservation.methodSig_eq MojoGrimoire.Check.DeclPreservation.lateGetter_eq
Calls produce the same signature or the same resolution error. This covers explicit and fieldwise initializers, reflected operator arguments, method overloads, and copy methods. Both programs defer the same getters.
:::

:::readable MojoGrimoire.Check.DeclPreservation.successors_eq MojoGrimoire.Check.DeclPreservation.reach_eq MojoGrimoire.Check.DeclPreservation.rejectedCycle_eq
Every field edge in a struct has the same destination. The bounded graph walk gives the same reached names or exhaustion result with any starting frontier and fuel. Recursive layout diagnostics therefore agree.
:::

:::readable MojoGrimoire.Check.DeclPreservation.checkFieldNames_eq MojoGrimoire.Check.DeclPreservation.checkTrivialDestructor_eq MojoGrimoire.Check.DeclPreservation.trivialMisfit_eq MojoGrimoire.Check.DeclPreservation.repeatedFieldwise_eq MojoGrimoire.Check.DeclPreservation.checkSignature_eq MojoGrimoire.Check.DeclPreservation.checkFunctionName_eq MojoGrimoire.Check.DeclPreservation.checkFieldDecls_eq MojoGrimoire.Check.DeclPreservation.checkCopying_eq MojoGrimoire.Check.DeclPreservation.checkCopyField_eq MojoGrimoire.Check.DeclPreservation.initParams_eq MojoGrimoire.Check.DeclPreservation.checkInits_congr MojoGrimoire.Check.DeclPreservation.checkInitDecls_eq
The parameters of each initializer reach the same struct declarations in the same order. Checking parameter and field declarations, active or replaced fieldwise initializers, and synthesized copy initializers produces the same verdict. This includes duplicate field or method names, repeated initializer signatures, and invalid copy policies. So do the two rules of `TrivialRegisterPassable`, a destructor and a field that is not register-passable. So does the check of every initializer, its receiver, then each parameter, then a repeated signature, before the fieldwise repeat, and the clash of a field named copy with the method a copyable struct has: making ownership explicit preserves each initializer's name, parameters, result type and reference origin.
:::

:::readable MojoGrimoire.Check.DeclPreservation.completeMembers_eq MojoGrimoire.Check.DeclPreservation.defaultMembers_eq MojoGrimoire.Check.DeclPreservation.completeOrder_eq MojoGrimoire.Check.DeclPreservation.declOrder_eq
Making ownership explicit preserves the validity of recorded declaration and member ordering. A complete order is reused. For empty or malformed metadata, both programs choose the same fallback with every struct and function.
:::

:::readable MojoGrimoire.Check.DeclPreservation.declFun_eq MojoGrimoire.Check.DeclPreservation.typeOrder_eq MojoGrimoire.Check.DeclPreservation.matchingFuns_eq MojoGrimoire.Check.DeclPreservation.namedFuns_eq
Making ownership explicit preserves each free function's name and
place, the order in which the type phase visits the declarations and
the signatures a call looks up.
:::

:::readable MojoGrimoire.Check.DeclPreservation.delCount_eq MojoGrimoire.Check.DeclPreservation.resolveStruct_eq MojoGrimoire.Check.DeclPreservation.resolveReached_eq MojoGrimoire.Check.DeclPreservation.resolveConformances_eq MojoGrimoire.Check.DeclPreservation.resolveParams_eq MojoGrimoire.Check.DeclPreservation.resolveSignature_eq
Making ownership explicit keeps the number of a struct's `__del__` methods, and recursive struct resolution gives the exact same located rejection or the same ordered list of started declarations. The theorem covers every fuel, starting stack and set of already started structs. Checking the conformances of the structs that a signature names, resolving the struct that a signature reaches, the structs that a list of parameters reaches, and then a signature's parameters and result, gives the same verdict and the same started declarations.
:::

```pins
MojoGrimoire.Check.DeclPreservation.declFun_eq 15397903278325221766

MojoGrimoire.Check.DeclPreservation.typeOrder_eq 2366073248111873290

MojoGrimoire.Check.DeclPreservation.matchingFuns_eq 11666349985220980929

MojoGrimoire.Check.DeclPreservation.namedFuns_eq 13667086016101842265

MojoGrimoire.Check.DeclPreservation.findStruct_eq 1769151302522711174

MojoGrimoire.Check.DeclPreservation.findFun_eq 921405730128668661

MojoGrimoire.Check.DeclPreservation.findMethod_eq 15192423647645068664

MojoGrimoire.Check.DeclPreservation.fieldTy_eq 7717870084347249450

MojoGrimoire.Check.DeclPreservation.declaresDestructor_eq 11234987590074624641

MojoGrimoire.Check.DeclPreservation.validTy_eq 10113124642409769190

MojoGrimoire.Check.DeclPreservation.declarableTy_eq 18047531430150926449

MojoGrimoire.Check.DeclPreservation.typeNameError_eq 10971983399958270184

MojoGrimoire.Check.DeclPreservation.typeError_eq 4402409461067062358

MojoGrimoire.Check.DeclPreservation.rejectTypeName_eq 5684369527400275811

MojoGrimoire.Check.DeclPreservation.copyingOf_eq 105253443576116687

MojoGrimoire.Check.DeclPreservation.byValueIn_eq 9545396950126930872

MojoGrimoire.Check.DeclPreservation.elabFun_swap 17838699144339707077

MojoGrimoire.Check.DeclPreservation.reflectedSig_eq 17899904774367510813

MojoGrimoire.Check.DeclPreservation.callSig_eq 11895635831801452759

MojoGrimoire.Check.DeclPreservation.methodSig_eq 2509626914321689959

MojoGrimoire.Check.DeclPreservation.lateGetter_eq 15970195769039172054

MojoGrimoire.Check.DeclPreservation.successors_eq 1667572614755892663

MojoGrimoire.Check.DeclPreservation.reach_eq 12200700010803213885

MojoGrimoire.Check.DeclPreservation.rejectedCycle_eq 2350093493481751723

MojoGrimoire.Check.DeclPreservation.checkFieldNames_eq 4924200557322411297

MojoGrimoire.Check.DeclPreservation.checkTrivialDestructor_eq 6680971826411551489

MojoGrimoire.Check.DeclPreservation.trivialMisfit_eq 8355321890806359238

MojoGrimoire.Check.DeclPreservation.repeatedFieldwise_eq 10737719147165679178

MojoGrimoire.Check.DeclPreservation.checkSignature_eq 333786298784887290

MojoGrimoire.Check.DeclPreservation.checkFunctionName_eq 14306471993379940403

MojoGrimoire.Check.DeclPreservation.checkFieldDecls_eq 511575496853945505

MojoGrimoire.Check.DeclPreservation.checkCopying_eq 16525886143019615318

MojoGrimoire.Check.DeclPreservation.checkCopyField_eq 17329411365568001932

MojoGrimoire.Check.DeclPreservation.initParams_eq 1226417204565074688

MojoGrimoire.Check.DeclPreservation.checkInits_congr 16139947416260186186

MojoGrimoire.Check.DeclPreservation.checkInitDecls_eq 11672953307126048564

MojoGrimoire.Check.DeclPreservation.completeMembers_eq 5297946942155372538

MojoGrimoire.Check.DeclPreservation.defaultMembers_eq 5338774902124231062

MojoGrimoire.Check.DeclPreservation.completeOrder_eq 14675472242572881008

MojoGrimoire.Check.DeclPreservation.declOrder_eq 5734179185892532965

MojoGrimoire.Check.DeclPreservation.resolveStruct_eq 12545772462347829840

MojoGrimoire.Check.DeclPreservation.delCount_eq 6948735123825496890

MojoGrimoire.Check.DeclPreservation.resolveReached_eq 6322527694922367527

MojoGrimoire.Check.DeclPreservation.resolveConformances_eq 5555502937380622625

MojoGrimoire.Check.DeclPreservation.resolveParams_eq 14933808874610542364

MojoGrimoire.Check.DeclPreservation.resolveSignature_eq 15020481062811898444

MojoGrimoire.Check.DeclPreservation.registerOrigin_eq 2051474693097988134
```
