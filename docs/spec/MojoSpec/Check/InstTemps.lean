import VersoManual
import MojoGrimoire.Check.InstTemps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction of unnamed results" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.instTemporary MojoGrimoire.Check.instConversion MojoGrimoire.Check.instBorrowed MojoGrimoire.Check.instExprTemps MojoGrimoire.Check.instArgTemps MojoGrimoire.Check.instPlaceTemps MojoGrimoire.Check.instStmtTemps
*Where unnamed values are destroyed.* Discarding a value instantiates
its destructor. For example, `_ = D(1)` destroys the newly constructed
value. Locating a place or a reference result creates no such value.
A call destroys the temporaries that it borrows, the last made first,
including those in a nested argument or a subscript. A parameter
passed by ownership leaves destruction to the called body.

The same rules apply to a call through a function value. Evaluating
the callee can itself borrow temporaries. Discarding the result or
lending it to another call destroys it according to the result type
of the function value. When a function name converts to a type that
takes an argument by ownership where the function only reads it,
the conversion supplies the destruction of that argument after the
call. The last such argument is destroyed first.

A search compares elements for equality and then destroys its borrowed
temporary, if any. Instantiation visits this
destruction before the element comparison.
:::

```pins
MojoGrimoire.Check.instTemporary 4894044266756937562

MojoGrimoire.Check.instBorrowed 16741735388862614485

MojoGrimoire.Check.instExprTemps 14064370945956568071

MojoGrimoire.Check.instArgTemps 2377073295192140632

MojoGrimoire.Check.instPlaceTemps 11041083754047100470

MojoGrimoire.Check.instStmtTemps 8852060856737418769

MojoGrimoire.Check.instConversion 12071888790840635210
```
