import VersoManual
import MojoGrimoire.Comptime.Grant
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a claim gives a type: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.withBound MojoGrimoire.Comptime.widen MojoGrimoire.Comptime.grantHeld MojoGrimoire.Comptime.withFacts MojoGrimoire.Comptime.reachStruct
*Rule: conformances by a claim.* Where `conforms_to(T, K)` is known, `T` has
what `K` promises, as if its bound named `K`: the methods, the static methods and
the initializers. For a struct with a condition, `conforms_to(B[T], K)` and the
condition are one claim, so each gives the other: where the condition of `K` is
known to hold, `B[T]` is a `K`.
:::

:::readable MojoGrimoire.Comptime.Scope.factsOf?
*Definition: what is known of a variable.* The claims that hold where it is declared, and not those that a later `comptime if` or
`comptime assert` adds.
:::

:::readable MojoGrimoire.Comptime.Scope.neverHolds MojoGrimoire.Comptime.unmetByLibrary
*Rule: a branch that never runs.* In a branch whose condition is false for all values of the
parameters, all that has a condition holds: `B[M]` has each conformance and each method with
a `where`, and so have `List[M]` and the other types of the library. A type parameter
meets any bound there. What has no condition stays an error: `M` and a type parameter get no
methods.
```
struct M(Movable):
    pass

def show(xs: List[M]):
    comptime if conforms_to(M, Copyable):
        var ys = xs.copy()  # valid, and never runs
```
:::

```pins
MojoGrimoire.Comptime.widen 5449255913017419075

MojoGrimoire.Comptime.grantHeld 6774996438695258392

MojoGrimoire.Comptime.withFacts 15912529726423304677

MojoGrimoire.Comptime.reachStruct 9565349879480083679

MojoGrimoire.Comptime.Scope.neverHolds 7859918432602658461

MojoGrimoire.Comptime.unmetByLibrary 1866710899228012978

MojoGrimoire.Comptime.withBound 10458370473272784488

MojoGrimoire.Comptime.Scope.factsOf? 6230193839979410781
```
