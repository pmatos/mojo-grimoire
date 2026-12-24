import VersoManual
import MojoGrimoire.Parse.Packs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Copies of functions with any number of arguments: readable blocks" =>

:::moduleDocs
:::

Which copies of a function with `*xs: X` a program has.

:::readable MojoGrimoire.Parse.hasPack MojoGrimoire.Parse.spreadParams MojoGrimoire.Parse.PackDecl.key MojoGrimoire.Parse.PackDecl.copy MojoGrimoire.Parse.PackDecl.single
*Rule: a call with $`n` arguments for `*xs`* is a call of the function that has
$`n` parameters of the type `X` in that place, with the same convention. The
declaration is checked once as the function of one argument, whether the program
calls it or not. A function cannot return a reference to an element of `xs`.
:::

:::readable MojoGrimoire.Parse.packGather MojoGrimoire.Parse.packElement
*Rule: one lifetime.* `xs` refers to all the arguments at once, so a use of one
element is a use of them all.
:::

:::readable MojoGrimoire.Parse.valueName MojoGrimoire.Parse.Place.callSizes MojoGrimoire.Parse.Expr.callSizes MojoGrimoire.Parse.Expr.listCallSizes MojoGrimoire.Parse.Stmt.callSizes MojoGrimoire.Parse.Stmt.blockCallSizes MojoGrimoire.Parse.programCallSizes MojoGrimoire.Parse.PackDecl.sizes MojoGrimoire.Parse.PackDecl.copyName
*Notation: numbers of arguments.* The numbers $`n` for which a program needs a
copy are those of its calls, of its subscripts, and of the bodies of the copies.
:::

:::readable MojoGrimoire.Parse.withoutArchetypes MojoGrimoire.Parse.declareGeneric MojoGrimoire.Parse.addCopy MojoGrimoire.Parse.packDecls MojoGrimoire.Parse.packRounds
*Notation: declaring the copies.* A copy of a generic function has its type
parameters. A copy of a method belongs to its struct, and a copy of an
initializer makes a value as it does.
:::

:::readable MojoGrimoire.Parse.withoutUnpacks MojoGrimoire.Parse.withoutPrintedUnpacks MojoGrimoire.Parse.withPacks
*Rule: `*e` elsewhere.* Outside a function with `*xs` no value can stand in `*e`.
:::

```pins
MojoGrimoire.Parse.hasPack 16333217167833396668

MojoGrimoire.Parse.spreadParams 1137126693204627315

MojoGrimoire.Parse.PackDecl.key 15721606279214884101

MojoGrimoire.Parse.PackDecl.copy 12894696853690588855

MojoGrimoire.Parse.PackDecl.single 10550900412012135904

MojoGrimoire.Parse.packGather 5356183225978339611

MojoGrimoire.Parse.packElement 1582926292193824475

MojoGrimoire.Parse.valueName 15718218737395964160

MojoGrimoire.Parse.Place.callSizes 10204315480770309695

MojoGrimoire.Parse.Expr.callSizes 6902858322471769473

MojoGrimoire.Parse.Expr.listCallSizes 12525890317460671471

MojoGrimoire.Parse.Stmt.callSizes 788692963359704286

MojoGrimoire.Parse.Stmt.blockCallSizes 9022258727847377082

MojoGrimoire.Parse.programCallSizes 6271208661772156112

MojoGrimoire.Parse.PackDecl.sizes 18071784378237556536

MojoGrimoire.Parse.PackDecl.copyName 10514340464600488235

MojoGrimoire.Parse.withoutArchetypes 16079550425322702267

MojoGrimoire.Parse.declareGeneric 4978685359669764138

MojoGrimoire.Parse.addCopy 6014299429899389711

MojoGrimoire.Parse.packDecls 1500710778332488460

MojoGrimoire.Parse.packRounds 6835369067563396610

MojoGrimoire.Parse.withoutUnpacks 11222513366566827521

MojoGrimoire.Parse.withoutPrintedUnpacks 8825392729221370648

MojoGrimoire.Parse.withPacks 3139704890982104305
```
