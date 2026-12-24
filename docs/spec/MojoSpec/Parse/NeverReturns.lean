import VersoManual
import MojoGrimoire.Parse.NeverReturns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that never return: readable blocks" =>

:::moduleDocs
:::

A program may end inside a call, as in `exit(1)`. The variables that hold a
value then do not die: the program ends with them in place. So in

```
var x = T(1)
use(x)
if c:
    exit(1)
print("end")
```

the variable `x` does not die right after `use(x)`. It lives until after the
test, and dies where the path that goes on starts.

:::readable MojoGrimoire.Parse.neverIn MojoGrimoire.Parse.neverInAny MojoGrimoire.Parse.neverAt
*Definition: a statement that never ends.* A call never returns when the
declared result of the function, the method or the function value that it calls
is `Never`. A statement never ends when it evaluates such a call whatever its
values are, so not when the call stands on the right of `and` or `or`. What a
function does inside does not count, only what it declares.
:::

:::readable MojoGrimoire.Parse.Gone MojoGrimoire.Parse.Gone.join MojoGrimoire.Parse.Flow MojoGrimoire.Parse.Flow.leaves MojoGrimoire.Parse.filledPlace MojoGrimoire.Parse.movedIn MojoGrimoire.Parse.movedInAll MojoGrimoire.Parse.movedAt
*Definition: the places without a value.* At each point of a body, these are
the places that some path to that point leaves without a value: a variable
declared without one, and a place moved by $`p\,\hat{}` or by a method that
owns its receiver. An assignment to a place gives it and all its parts a value
again. Where paths meet, the places of all of them count. A point that no path
reaches has no such places.
:::

:::readable MojoGrimoire.Parse.neverStmt MojoGrimoire.Parse.neverBlock MojoGrimoire.Parse.simpleNever
*Definition: the paths of a body.* Both branches of an `if` start after its
test, and one that a literal condition rules out is on no path. The body of a
loop starts after the test, from what comes before the loop, from its own end
and from each `continue`. A handler starts at each statement of the protected
body that may raise, and a `finally` at every way out of what it guards. The
cases of a `match` after the first start where the case before them failed: at a
test that does not hold, or at its `if` clause. The
variables of a block are in scope up to its end. `return e`, where `e` never
returns and the function is itself declared `-> Never`, is the call `e`.
:::

:::readable MojoGrimoire.Parse.Owners MojoGrimoire.Parse.Owners.named MojoGrimoire.Parse.lentToExit MojoGrimoire.Parse.useForever
*Rule: a call that never returns uses every variable.* It uses each variable in
scope that owns its value, one named `_` too, and each `mut` parameter, if the
whole value is there on every path to the call. The hidden variables that the
test of an `elif` needs are not in scope after that test. The use has no end,
so no variable dies at the call. A variable that is
without its value on some path is not used, and dies by the rule for any
other statement. One with only a part moved out would have to die there, which
is `partiallyDestroyed`. That holds for a `mut` parameter too, but not for the
`self` of an initializer, which is not used while a field has no value. Its
fields then die at their last use. `exit(self.a)` is one that has no end, since
`exit` reads its argument by reference.

What follows the call is a loop without an end that uses those variables, and
the temporaries that stay. So
no path leads from the call to the end of the function, and the function needs
no `return` there.
:::

:::readable MojoGrimoire.Parse.neverFun MojoGrimoire.Parse.withNever
*Definition: the calls that never return in a program.* The rule holds in every
function, initializer, method and destructor. The parameters that own their
values are the `var`, `deinit` and `out` ones, and an `out` parameter has no
value at the start.
:::

```pins

MojoGrimoire.Parse.Gone 12382143994054230733

MojoGrimoire.Parse.neverIn 4650368377565891818

MojoGrimoire.Parse.neverInAny 3391020198321988198

MojoGrimoire.Parse.neverAt 15566855018073860461

MojoGrimoire.Parse.Gone.join 17075151986814841883

MojoGrimoire.Parse.Flow 502296509281041441

MojoGrimoire.Parse.Flow.leaves 17855189030482146127

MojoGrimoire.Parse.filledPlace 4011394577692875737

MojoGrimoire.Parse.movedIn 18081487245558521948

MojoGrimoire.Parse.movedInAll 5661988998686885771

MojoGrimoire.Parse.movedAt 14159412722609870854

MojoGrimoire.Parse.neverStmt 5285731722391069005

MojoGrimoire.Parse.neverBlock 9238172623370964576

MojoGrimoire.Parse.simpleNever 5734612573313467320

MojoGrimoire.Parse.Owners 9445267459818618047

MojoGrimoire.Parse.Owners.named 10107491191590035960

MojoGrimoire.Parse.useForever 7532278131111852729

MojoGrimoire.Parse.neverFun 15234701636477657264

MojoGrimoire.Parse.withNever 9679052187369405766

MojoGrimoire.Parse.lentToExit 16067700106705756421
```
