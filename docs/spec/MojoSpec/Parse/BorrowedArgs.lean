import VersoManual
import MojoGrimoire.Parse.BorrowedArgs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.BorrowedArgs`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Transfers that a call borrows: readable blocks" =>

:::moduleDocs
:::

A transfer `p^` given to a parameter that does not own it moves nothing:
the callee borrows $`p` read-only, $`p` stays initialized, and the call
is a use of $`p`, which dies after it when it is not used later. So with
`def fr(a: T)`, `fr(x^)` followed by `print(x.n)` prints the value of
$`x`.

:::readable MojoGrimoire.Parse.borrowedField MojoGrimoire.Parse.callBorrows MojoGrimoire.Parse.valueBorrows MojoGrimoire.Parse.borrowArgs
*Rule: the parameters that borrow a transfer.* A read or a `ref`
parameter of a function, a method or a function value borrows a
transfer given to it. So does a field of a `@fieldwise_init` initializer
whose type is register-passable and needs no destruction: the
initializer borrows the transfer and copies it into the field. A `mut`
parameter keeps the transfer, which it cannot take.
:::

:::readable MojoGrimoire.Parse.namedTy MojoGrimoire.Parse.borrowPlace MojoGrimoire.Parse.borrowExpr MojoGrimoire.Parse.borrowExprs MojoGrimoire.Parse.borrowStmt MojoGrimoire.Parse.borrowBlock MojoGrimoire.Parse.borrowFun MojoGrimoire.Parse.borrowProgram
*Rule: borrowed transfers in a program.* Each transfer that a call
borrows is the borrowed place `p^` (`Place.transferred`), in every
expression of every body, with the types of the variables and references declared before
it. The call may be the receiver's own place or name one, as in `f(x^).n`, and its receiver may be
a reference, whose type is that of what it names (`namedTy`).
:::

```pins
MojoGrimoire.Parse.borrowedField 16518610050526899698

MojoGrimoire.Parse.callBorrows 3369059750919254480

MojoGrimoire.Parse.valueBorrows 9396131907139990405

MojoGrimoire.Parse.borrowArgs 4230026844011736168

MojoGrimoire.Parse.borrowPlace 960824350577239651

MojoGrimoire.Parse.borrowExpr 7291066417435650468

MojoGrimoire.Parse.borrowExprs 1711295300456269708

MojoGrimoire.Parse.borrowStmt 12983083005365083740

MojoGrimoire.Parse.borrowBlock 13309834169869094423

MojoGrimoire.Parse.borrowFun 10401381969856529280

MojoGrimoire.Parse.borrowProgram 2934862834697570319

MojoGrimoire.Parse.namedTy 10139650884020644704
```
