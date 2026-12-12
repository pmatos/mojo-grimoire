import VersoManual
import MojoGrimoire.Check.ListPassing
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Borrowing a list and its elements" =>

:::moduleDocs
:::

A call may pass the same list twice to `read` parameters. If a call passes an element to a `mut` parameter, it may pass neither the list nor another element of it by location, even at a different index.

:::readable MojoGrimoire.Check.ListBorrow
For a list variable `xs` that is not an alias, consider two forms of borrow. The first passes `xs` to a `read` or `mut` parameter of its list type. The second passes `xs[i]` to a `mut` parameter of the element type.
:::

:::readable MojoGrimoire.Check.locationArgs_mutListElement MojoGrimoire.Check.ListBorrow.location
Each such argument contributes one location with the convention of its parameter. Its shape starts at `xs` and has either no steps for the whole list or one list step for the element. In particular, a mutable element of a list of integers has a list step even though the element itself is an integer.
:::

:::readable MojoGrimoire.Check.locationArgs_prepend MojoGrimoire.Check.locationArgs_selected
The first argument contributes its locations before those of the remaining arguments. Selecting arguments that each contribute a single location therefore selects those locations in the same order, even when other arguments contribute no location.
:::

:::readable MojoGrimoire.Check.checkExclusive_list MojoGrimoire.Check.listArgumentsApart
A whole list or an element passed to a `mut` parameter clashes with every other location of that list or of an element of it. Consequently, in a call that satisfies exclusivity, two borrows of the forms above from the same list variable must both be reads. The rule applies in either argument order.
:::

:::readable MojoGrimoire.Check.checkExprAs_listArguments MojoGrimoire.Check.checkExprAs_listArgumentsApart
For every valid call expression with a resolved signature, the arguments
match the parameters in the state on entry to the call. The exclusivity
condition holds for the variables in scope in that same state.
:::

:::readable MojoGrimoire.Check.checkArg_readListLiteral
For a read-only list parameter in an ordinary call, a literal of integers or booleans with no getter cleanup matches as follows. Its elements must pass as owned operands of the element type and their reads must remain valid together. The resulting list must have the parameter's type. The literal itself contributes no place.
:::

```pins
MojoGrimoire.Check.ListBorrow 18338966295451154169

MojoGrimoire.Check.locationArgs_mutListElement 223025219703727254

MojoGrimoire.Check.ListBorrow.location 11360616021410459283

MojoGrimoire.Check.locationArgs_prepend 859291857780872880

MojoGrimoire.Check.locationArgs_selected 12869523874236432075

MojoGrimoire.Check.checkExclusive_list 12115461033441743995

MojoGrimoire.Check.listArgumentsApart 14978560605885328983

MojoGrimoire.Check.checkExprAs_listArguments 3632986761677508668

MojoGrimoire.Check.checkExprAs_listArgumentsApart 6784913804530580967

MojoGrimoire.Check.checkArg_readListLiteral 16921826853666942714
```
