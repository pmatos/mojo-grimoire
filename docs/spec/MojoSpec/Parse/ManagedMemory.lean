import VersoManual
import MojoGrimoire.Parse.ManagedMemory
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Memory that is given back by itself" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.managedTy MojoGrimoire.Parse.managedNames MojoGrimoire.Parse.managedSource MojoGrimoire.Parse.managedDecl
*Rule: managed memory.* A `ManagedAllocation[T]` is moved and never copied. It has `len(m)`,
`m.layout()` and `m.unsafe_ptr()`, as an `Allocation` has them, but no method that takes the memory out again.
Its destruction gives the memory back.
:::

:::readable MojoGrimoire.Parse.managed MojoGrimoire.Parse.intoManagedSource MojoGrimoire.Parse.ownMemoryDecl
*Rule: where it comes from.* `a^.into_managed()` and `ManagedAllocation(a^)` take the memory of an `Allocation`.
The destruction of a value of type $`T` must do nothing, since the values that are still in the memory are not
destroyed. For any other $`T` the method is `violatedConstraint`.

```
var m = alloc(Layout[Int](length=4)).into_managed()
m.unsafe_ptr()[] = 5
print(len(m), m.unsafe_ptr()[])  # 4 5
```
:::

```pins
MojoGrimoire.Parse.managedTy 15640643356064329852

MojoGrimoire.Parse.managedNames 1955934232085203472

MojoGrimoire.Parse.managedSource 382601354322962417

MojoGrimoire.Parse.managedDecl 9822721484853442123

MojoGrimoire.Parse.managed 12590776013738782215

MojoGrimoire.Parse.intoManagedSource 7828000185542534588

MojoGrimoire.Parse.ownMemoryDecl 11758519509178051065
```
