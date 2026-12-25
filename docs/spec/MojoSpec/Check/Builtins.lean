import VersoManual
import MojoGrimoire.Check.Builtins
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions of the prelude: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.builtinPrint
*Definition: the standard library's print.* `print(…)` on a line of its
own is the `print` statement when the program declares no struct and no
function named `print`, and no variable in scope has that name. A struct
or a function of that name hides it, as one named `range` hides `range`,
and inference makes the statement a call of it.
:::

:::readable MojoGrimoire.Check.builtinName
*Rule: a name of the prelude.* An assignment without `var` whose target is
a name of the standard library's prelude, with no variable in scope of
that name, assigns the library's declaration, which may not change. A
struct or a function of the program of that name hides it. Names used
while resolving signatures are a smaller list: the declarations treated
as builtins, rather than every immutable prelude target.
:::

:::readable MojoGrimoire.Check.builtinRange (pin := MojoGrimoire.Check.rangeParams)
*Definition: the standard library's range.* A call of $`f` is the
standard library's `range` when $`f` is `range` and the program declares
no struct and no function of that name; validation also needs
that no variable in scope has it. It then takes one, two or three
numbers, each `read`: the end; the start and the end; or the
start, the end and the step. Called with no argument it is given one
parameter, and with more than three, three; validation rejects a wrong
number of arguments itself.
:::

:::readable MojoGrimoire.Check.builtinIteration MojoGrimoire.Check.iterationResult MojoGrimoire.Check.iterationMisfit (pin := MojoGrimoire.Check.rangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder)
*Iterator results.* A variable, function or struct named `iter` or
`next` hides the corresponding library function. Applied to a range,
the library's `iter` gives a range of the same type and `next` gives
an element of that range's scalar type. A number, a vector, a Boolean
and `None` fit neither function.
:::

```pins
MojoGrimoire.Check.builtinName 17728861036149340203

MojoGrimoire.Check.builtinRange 7744336694334978188

MojoGrimoire.Check.builtinIteration 14960901605216731727

MojoGrimoire.Check.iterationResult 12211267176712237581

MojoGrimoire.Check.iterationMisfit 13558840212062395865

MojoGrimoire.Check.builtinPrint 5034768518519786675

MojoGrimoire.Check.rangeParams 2093361510422822175

MojoGrimoire.Check.rangeMethod 15859336576579010222

MojoGrimoire.Check.rangeMethodBuilder 11554001467787138864
```
