import VersoManual
import MojoGrimoire.Parse.BoundErrors
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Errors that a bound declares" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.withBoundErrors MojoGrimoire.Parse.tryErrors MojoGrimoire.Parse.stmtTryErrors MojoGrimoire.Parse.markTry MojoGrimoire.Parse.markTries MojoGrimoire.Parse.markedErrors
*Rule: the errors of a `try` in a generic function.* They are those that the bounds
of its type parameters declare, for every type argument. So in

```
trait R:
    def run(self) raises EA -> Int: ...

def go[T: R](t: T) -> Int:
    try:
        return t.run()
    except e:
        return e.n
```

`e` is an `EA`, also in the instance for a struct whose `run` raises nothing. An error
whose type depends on a type parameter has in each instance the type that the
argument gives.
:::

```pins

MojoGrimoire.Parse.withBoundErrors 13236459635406666857

MojoGrimoire.Parse.tryErrors 5907371100122944347

MojoGrimoire.Parse.stmtTryErrors 3237593015003022278

MojoGrimoire.Parse.markTry 8764898303789861272

MojoGrimoire.Parse.markTries 7703381917719488571

MojoGrimoire.Parse.markedErrors 11297378755779497373
```
