import VersoManual
import MojoGrimoire.Comptime.PackUses
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Uses of arguments of several types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.wholePack MojoGrimoire.Comptime.namePackUses MojoGrimoire.Comptime.typePackUses MojoGrimoire.Comptime.Place.packUses MojoGrimoire.Comptime.ownParts MojoGrimoire.Comptime.ownPackUses MojoGrimoire.Comptime.Stmt.within MojoGrimoire.Comptime.newPackName MojoGrimoire.Comptime.packIndices
*Definition: which element a text names.* Where a declaration is checked for any
number of arguments, no element of `a` has a place yet. Each text that stands as
an index does: `a[i]` and `a[i]` are one place of one type, and `a[0]` and `a[1]`
are two. A name that `ref b = a` or `var b = a^` gives is another name of `a`.
`len(a)` is no use of an element.
:::

:::readable MojoGrimoire.Comptime.Expr.givesPack MojoGrimoire.Comptime.Stmt.withPackUses
*Rule: they die together.* The arguments for a `var *a` belong to the function.
They live until the statement that is the last to use any of them has run, and
then die together, the last one first:

```
def f[*Ts: Writable](var *a: *Ts):
    show(a[0])
    show(a[1])  # both die after this
    print("end")
```

`g(*a^)` gives all of them away.
:::

```pins
MojoGrimoire.Comptime.wholePack 11529761670171184831

MojoGrimoire.Comptime.namePackUses 12450823119452624532

MojoGrimoire.Comptime.typePackUses 277552181050318411

MojoGrimoire.Comptime.Place.packUses 16048284983726625305

MojoGrimoire.Comptime.ownParts 12270250363958959603

MojoGrimoire.Comptime.ownPackUses 9307650370976069544

MojoGrimoire.Comptime.Stmt.within 11222620709008524653

MojoGrimoire.Comptime.newPackName 14437659106959873645

MojoGrimoire.Comptime.packIndices 10461381660080420631

MojoGrimoire.Comptime.Expr.givesPack 10328427048849756897

MojoGrimoire.Comptime.Stmt.withPackUses 6867850195205098037
```
