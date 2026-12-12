import VersoManual
import MojoGrimoire.Soundness.ScalarWrites
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignments to outer scalar locals" =>

:::moduleDocs
:::

The effects of a scalar block record which existing variables it may assign, independently of the values that determine the path through the block.

:::readable MojoGrimoire.Soundness.falls MojoGrimoire.Soundness.fallsBlock MojoGrimoire.Soundness.scalarWrites MojoGrimoire.Soundness.scalarWritesBlock
A return ends its path. A conditional can finish only through a possible arm that reaches its end. A loop of this fragment has no break and can finish normally only on a false test. A block can reach its end when each statement can. A direct assignment may write its named variable, unless that variable is a reference of the function: a write through a reference leaves the reference as it was. A branch or loop may write any variable that an assignment in a reachable body that can finish may write. A body that always returns contributes nothing to the code after it. A declaration introduces a fresh local and contributes no assignment to an existing one.
:::

:::readable MojoGrimoire.Soundness.ScalarChange MojoGrimoire.Soundness.ScalarChanges MojoGrimoire.Soundness.ScalarChanges.layout MojoGrimoire.Soundness.ScalarChanges.full
An assignment effect relates the same outer locals in the same order. Their names, types and access modes agree, and definitely full locals stay full. A local is still definitely vacant precisely when it entered vacant and the construct contains no assignment to its name.
:::

:::readable MojoGrimoire.Soundness.ScalarChanges.unchanged MojoGrimoire.Soundness.ScalarChanges.assignVar MojoGrimoire.Soundness.ScalarChanges.then_
An unchanged scope has the empty assignment effect, and an assignment to a variable that is no reference of the function has the effect of writing that variable. For consecutive constructs a local can be assigned when either construct can assign it.
:::

:::readable MojoGrimoire.Soundness.BlockChanges MojoGrimoire.Soundness.BlockChanges.outer MojoGrimoire.Soundness.BlockChanges.unchanged MojoGrimoire.Soundness.BlockChanges.declare
A block can add new locals at the front. Removing these locals exposes exactly the outer variables and their assignment effects. A declaration extends the prefix by one and leaves the outer cells unchanged.
:::

:::readable MojoGrimoire.Soundness.ScalarChanges.split MojoGrimoire.Soundness.BlockChanges.then_
The effects on a scope split between its newly bound variables and its enclosing variables. Consecutive block effects retain every possible assignment to the enclosing scope.
:::

```pins
MojoGrimoire.Soundness.falls 14643125761166952266

MojoGrimoire.Soundness.fallsBlock 7291657534972003932

MojoGrimoire.Soundness.scalarWrites 4308978250529285762

MojoGrimoire.Soundness.scalarWritesBlock 1022503533868776292

MojoGrimoire.Soundness.ScalarChange 11138858886666418630

MojoGrimoire.Soundness.ScalarChanges 8767100961577847707

MojoGrimoire.Soundness.ScalarChanges.layout 4780130092830711904

MojoGrimoire.Soundness.ScalarChanges.full 5394703814704211792

MojoGrimoire.Soundness.ScalarChanges.unchanged 12872329443270705036

MojoGrimoire.Soundness.ScalarChanges.assignVar 12332119356082392882

MojoGrimoire.Soundness.ScalarChanges.then_ 899472562458700924

MojoGrimoire.Soundness.BlockChanges 5502047544613672757

MojoGrimoire.Soundness.BlockChanges.outer 5947797976809829691

MojoGrimoire.Soundness.BlockChanges.unchanged 4663680066546052288

MojoGrimoire.Soundness.BlockChanges.declare 1300266738312242058

MojoGrimoire.Soundness.ScalarChanges.split 8226317800952740799

MojoGrimoire.Soundness.BlockChanges.then_ 446474339854591724
```
