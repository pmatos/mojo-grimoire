import VersoManual
import MojoGrimoire.Check.KnownTests
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Tests that variables make known: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.KnownValues MojoGrimoire.Check.KnownValues.settle MojoGrimoire.Check.KnownValues.literal?
*Definition: known values.* A variable of the type `Int` or `Bool` has a known value after a
statement stores one in it that can be computed from literals and from other known variables. An
operator that reads the variable then reads the value.
:::

:::readable MojoGrimoire.Check.mayStore MojoGrimoire.Check.changesIn MojoGrimoire.Check.blockChanges
*Definition: what may change a variable.* A statement may change a variable when it assigns to it,
declares it again, refers to it by a reference, or gives it to a call. An operator only reads it.
:::

:::readable MojoGrimoire.Check.settleBlock MojoGrimoire.Check.settleStmt
*Rule: what is known after a statement.* After an `if` whose test is known, what its branch knows is
known. After any other `if`, a variable has a known value when both branches give it the same one. In
a loop and after it, a variable that the loop may change has none. The handler of a `try` whose
body raises nothing never runs. A variable that holds a function and that nothing reads
is no use of that function.

```
def main():
    var c = 3
    if c == 4:
        print(external_call["labs", Int](Int32(-5)))
    print(external_call["labs", Int](Int(-5)))  # 5
```

The first call passes `labs` another number of bits than the second one. It never runs, so the
program is valid.
:::

:::readable MojoGrimoire.Check.settledTests
*Definition: a body with known tests.* The parameters of a function have no known values, and neither
have the results of its calls.
:::

```pins

MojoGrimoire.Check.KnownValues 11744796621397478477

MojoGrimoire.Check.KnownValues.settle 10706527317024860588

MojoGrimoire.Check.KnownValues.literal? 10100695053458266198

MojoGrimoire.Check.mayStore 4039184910348187158

MojoGrimoire.Check.changesIn 11037328507894852840

MojoGrimoire.Check.blockChanges 8270085663942549199

MojoGrimoire.Check.settleBlock 43774078183701877

MojoGrimoire.Check.settleStmt 16080285304767268593

MojoGrimoire.Check.settledTests 14974879514413864128
```
