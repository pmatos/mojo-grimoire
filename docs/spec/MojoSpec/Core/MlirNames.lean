import VersoManual
import MojoGrimoire.Core.MlirNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of inline MLIR: readable blocks" =>

:::moduleDocs
:::


:::readable MojoGrimoire.Core.mlirName MojoGrimoire.Core.isMlirName MojoGrimoire.Core.mlirNamed? MojoGrimoire.Core.mlirCallee MojoGrimoire.Core.mlirCallee? MojoGrimoire.Core.mlirTextCallee MojoGrimoire.Core.mlirAttributeName MojoGrimoire.Core.mlirAttributeName? MojoGrimoire.Core.attributeOf? MojoGrimoire.Core.mlirUncalled MojoGrimoire.Core.standsAsWritten
*Definition: the forms as calls.* Each form of inline MLIR is a call of a name that holds a blank, so that no
program can write it. An operation is a call of its own name. Its attributes come first, each a call too, and
then its operands. An operation that nothing calls has a mark in the place of its operands. The attributes
and texts are not evaluated.
:::

:::readable MojoGrimoire.Core.machineIndexName MojoGrimoire.Core.otherMlirName MojoGrimoire.Core.heldIndexName MojoGrimoire.Core.indexTy MojoGrimoire.Core.heldIndexTy
*Definition: the types.* `__mlir_type.index` is the type of indices. A variable of a loop over
indices has a type of its own that holds one. Every other type of MLIR is one type here, of which nothing
is said but that it is no index.
:::

:::readable MojoGrimoire.Core.indexValueName MojoGrimoire.Core.heldValueName MojoGrimoire.Core.mlirReaches MojoGrimoire.Core.standsApart
*Definition: the numbers of indices.* One function gives an index as an `Int`, and one gives the index that
the variable of a loop holds. A function and an index are the elements that a loop
does not give as values of their type.
:::

:::readable MojoGrimoire.Core.mlirTextName MojoGrimoire.Core.mlirJoined MojoGrimoire.Core.mlirEntriesName MojoGrimoire.Core.malformedMlir MojoGrimoire.Core.mlirValueOf MojoGrimoire.Core.mlirCopied MojoGrimoire.Core.mlirRebound MojoGrimoire.Core.mlirNoValue MojoGrimoire.Core.mlirMade MojoGrimoire.Core.mlirParameter MojoGrimoire.Core.mlirFailed MojoGrimoire.Core.mlirFolded MojoGrimoire.Core.mlirInlined MojoGrimoire.Core.mlirInlined?
*Definition: the parts of the forms.* These names stand for a text between backticks, constants joined
in brackets, constants by name in braces, `Int(mlir_value=i)`, a copy that may be one of an index,
`rebind[__mlir_type.index](x)`, and a call of the type itself. Others mark what is known of an operation:
that a parameter stands where a constant must, that it has no result, and that it is a constant.
:::

:::readable MojoGrimoire.Core.writtenInteger? MojoGrimoire.Core.writtenIndex? MojoGrimoire.Core.indexConstant
*Definition: a written index.* A constant index holds an integer that is written, cut to 64 bits.
:::

```pins
MojoGrimoire.Core.mlirName 7337384985148029686

MojoGrimoire.Core.isMlirName 12040337242873201706

MojoGrimoire.Core.mlirNamed? 12476617630533190781

MojoGrimoire.Core.mlirCallee 2621129753552596742

MojoGrimoire.Core.mlirCallee? 16536988974270406834

MojoGrimoire.Core.mlirTextCallee 17533948476379316859

MojoGrimoire.Core.mlirAttributeName 13887097327163125339

MojoGrimoire.Core.mlirAttributeName? 6978332014791498932

MojoGrimoire.Core.attributeOf? 1717519412433678176

MojoGrimoire.Core.mlirUncalled 6101013837284199809

MojoGrimoire.Core.standsAsWritten 10454852936477723048

MojoGrimoire.Core.machineIndexName 16882689000733324831

MojoGrimoire.Core.otherMlirName 2635815632755020102

MojoGrimoire.Core.heldIndexName 3100739979501566606

MojoGrimoire.Core.indexTy 14062837796837358146

MojoGrimoire.Core.heldIndexTy 10116757478836122502

MojoGrimoire.Core.indexValueName 14898687646436801581

MojoGrimoire.Core.heldValueName 1266009047121934169

MojoGrimoire.Core.mlirReaches 8052681530407647075

MojoGrimoire.Core.standsApart 18157102166424056956

MojoGrimoire.Core.mlirTextName 14735583952944399398

MojoGrimoire.Core.mlirJoined 15349749386766644889

MojoGrimoire.Core.mlirEntriesName 10040204357865910738

MojoGrimoire.Core.malformedMlir 14373602442282536794

MojoGrimoire.Core.mlirValueOf 6053874107881736515

MojoGrimoire.Core.mlirCopied 16242623798160515302

MojoGrimoire.Core.mlirRebound 15841717695199245362

MojoGrimoire.Core.mlirNoValue 14949817962654821737

MojoGrimoire.Core.mlirMade 17559109845290558933

MojoGrimoire.Core.mlirParameter 2364458221812189506

MojoGrimoire.Core.mlirFailed 1210054842273201971

MojoGrimoire.Core.mlirFolded 11213955589388264435

MojoGrimoire.Core.mlirInlined 170587536552839926

MojoGrimoire.Core.mlirInlined? 17911789313245373459

MojoGrimoire.Core.writtenInteger? 12093061724096388854

MojoGrimoire.Core.writtenIndex? 8769162633248220726

MojoGrimoire.Core.indexConstant 5056796811560249215
```
