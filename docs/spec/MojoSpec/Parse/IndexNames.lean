import VersoManual
import MojoGrimoire.Parse.IndexNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Names of the type that takes an index: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.withIndexValues MojoGrimoire.Parse.indexValuesIn MojoGrimoire.Parse.Stmt.indexValues MojoGrimoire.Parse.Stmt.blockIndexValues MojoGrimoire.Parse.declaredNumbers
*Rule: a name of `Int` takes `mlir_value`.* `NAME(mlir_value=i)` is the number of the index $`i` where `NAME` means `Int`. The
innermost declaration around the call says what the name means. A parameter has its name in the whole function, and the
variable of a loop, a comprehension or a `lambda` in what it holds. A variable or a constant of a block has it from the
statement after its declaration to the end of the block. So `var Int = 3` in one block takes nothing from `Int` in another, and
neither does a type of a function, such as `def(mut Int) thin -> None`, which declares no name.
:::

:::readable MojoGrimoire.Parse.numberName MojoGrimoire.Parse.NumberName MojoGrimoire.Parse.namesIntLane MojoGrimoire.Parse.paramsInBrackets MojoGrimoire.Parse.applied? MojoGrimoire.Parse.numberFuel
*Definition: the names of `Int`.* These are `Int` itself, `Scalar[DType.int]`, and each constant that stands for a name of `Int`: one of
the file, of a block, or of a struct or a trait that it conforms to. A constant with parameters in brackets is one when its value is, with the arguments in the
place of its parameters: after `comptime Same[T: AnyType] = T`, `Same[Int]` is a name of `Int`.
:::

```pins
MojoGrimoire.Parse.withIndexValues 8583009266835401885

MojoGrimoire.Parse.indexValuesIn 17917398762743390742

MojoGrimoire.Parse.Stmt.indexValues 13963055019433931678

MojoGrimoire.Parse.Stmt.blockIndexValues 15383176731582169106

MojoGrimoire.Parse.declaredNumbers 9080576168224009992

MojoGrimoire.Parse.numberName 3712597365433708919

MojoGrimoire.Parse.NumberName 4441426944119694013

MojoGrimoire.Parse.namesIntLane 13324383358010861468

MojoGrimoire.Parse.paramsInBrackets 8779933624746526400

MojoGrimoire.Parse.applied? 5411826998907422921

MojoGrimoire.Parse.numberFuel 361150514108288911
```
