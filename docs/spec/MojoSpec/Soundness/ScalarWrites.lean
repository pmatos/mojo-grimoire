import VersoManual
import MojoGrimoire.Soundness.ScalarWrites
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignments to outer scalar locals" =>

:::moduleDocs (fingerprint := "15715233179326540306")
:::

The effects of a scalar block record which existing variables it may assign, independently of the values that determine the path through the block.

:::readable MojoGrimoire.Soundness.falls MojoGrimoire.Soundness.fallsBlock MojoGrimoire.Soundness.scalarWrites MojoGrimoire.Soundness.scalarWritesBlock (fingerprint := "7589154198198570584")
Control can reach the end of a statement unless it is a `return`, or a conditional neither of whose arms can finish; it can reach the end of a block when it can reach the end of each statement. A direct assignment may write its named variable. A branch or loop may write any variable that an assignment in a body that can finish may write; a body that always returns contributes nothing to the code after it. A declaration introduces a fresh local and contributes no assignment to an existing one.
:::

:::readable MojoGrimoire.Soundness.ScalarChange MojoGrimoire.Soundness.ScalarChanges MojoGrimoire.Soundness.ScalarChanges.layout MojoGrimoire.Soundness.ScalarChanges.full (fingerprint := "2978196348546383434")
An assignment effect relates the same outer locals in the same order. Their names, types and access modes agree, and definitely full locals stay full. A local is still definitely vacant precisely when it entered vacant and the construct contains no assignment to its name.
:::

:::readable MojoGrimoire.Soundness.ScalarChanges.unchanged MojoGrimoire.Soundness.ScalarChanges.then_ (fingerprint := "10061568060884590355")
An unchanged scope has the empty assignment effect. For consecutive constructs a local can be assigned when either construct can assign it.
:::

:::readable MojoGrimoire.Soundness.BlockChanges MojoGrimoire.Soundness.BlockChanges.outer MojoGrimoire.Soundness.BlockChanges.unchanged MojoGrimoire.Soundness.BlockChanges.declare (fingerprint := "17888153447249279863")
A block can add new locals at the front. Removing these locals exposes exactly the outer variables and their assignment effects. A declaration extends the prefix by one and leaves the outer cells unchanged.
:::

:::readable MojoGrimoire.Soundness.ScalarChanges.split MojoGrimoire.Soundness.BlockChanges.then_ (fingerprint := "6748294229283397588")
The effects on a scope split between its newly bound variables and its enclosing variables. Consecutive block effects retain every possible assignment to the enclosing scope.
:::
