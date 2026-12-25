import VersoManual
import MojoGrimoire.Core.DeclOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of declarations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.StructDecl.defaultMembers MojoGrimoire.Core.completeIndices MojoGrimoire.Core.completeIndices_perm MojoGrimoire.Core.StructDecl.completeMembers MojoGrimoire.Core.Program.completeOrder MojoGrimoire.Core.Program.declOrder
*Definition: the order of a program.* A complete order lists every
function, struct, field and method by its index exactly once, with one
entry for each defined initializer and destructor. Each group's indices
are a permutation of the indices in bounds. Only the last explicit
initializer has an entry when it replaces an earlier one.

A complete recorded order preserves the positions the program supplied.
A missing, repeated or out-of-range entry anywhere selects the full
default order for all declarations. This order visits the structs
and then the functions, with each struct's fields, initializer,
destructor and methods in that order. An empty order uses the same
default.
:::

```pins
MojoGrimoire.Core.StructDecl.defaultMembers 10544422209786645744

MojoGrimoire.Core.completeIndices 6465141614472743786

MojoGrimoire.Core.completeIndices_perm 7112229193325339141

MojoGrimoire.Core.StructDecl.completeMembers 1981090201351236384

MojoGrimoire.Core.Program.completeOrder 16347202198147346589

MojoGrimoire.Core.Program.declOrder 11425768525802433698
```
