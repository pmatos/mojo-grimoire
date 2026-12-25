import VersoManual
import MojoGrimoire.Check.Cycles
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Cycles`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Cycles of fields: readable blocks" =>

:::moduleDocs
:::

A struct cannot hold itself, directly or through arrays, since it would
have no finite layout. These definitions find the structs that the fields
of a struct lead to, and the cycles of fields that are rejected.

:::readable MojoGrimoire.Check.throughList
*Definition: list edges.* A field of type $`t` holds the struct it reaches
through a list when some list wraps it, under any number of arrays and
lists.
:::

:::readable MojoGrimoire.Check.successors
*Definition: successors.* A field leads to the struct of its element
type. The successors of a struct, through the fields whose type satisfies
a predicate, are the structs that those fields lead to, in field order.
:::

:::readable MojoGrimoire.Check.reentered MojoGrimoire.Check.cycleThrough MojoGrimoire.Check.leadsToDeinit MojoGrimoire.Check.deinitCycle MojoGrimoire.Check.copyCycle (pin := MojoGrimoire.Check.elemBase) (pin := MojoGrimoire.Check.throughList) (pin := MojoGrimoire.Check.successors)
*Definition: rejected cycles.* A field leads to the struct of its element
type, through a list when some list wraps it. A cycle of fields none of
which is through a list is rejected: a struct that holds itself, directly
or through arrays, has no finite layout. A cycle with a field through a
list is accepted, whatever its other fields, since the list keeps it
finite. Whether a struct $`S` can
be moved trivially is decided by a search from each of its fields
that is not through a list: it follows the fields of each struct in
order, none through a list, and rejects the first struct that it enters
a second time, $`S` itself or a struct on a cycle that $`S` reaches.
A struct whose search ended without entering one is not searched again:
it reaches no struct the search is within. Whether $`S` can be destroyed
trivially is decided by the same search, which enters no struct that
declares $`\mathsf{\_\_del\_\_}`; when $`S` declares one, there is
no search, as such a struct is not destroyed trivially. Whether a field that holds an
$`\mathsf{ImplicitlyCopyable}` struct $`T` by value can be copied
trivially is decided by the same search from $`T`, with no struct on its
path yet, along fields that lead to structs that can be copied: a struct
that cannot be copied is not copied trivially, whatever it holds.
Each step of the search adds a struct of the program not entered yet,
except perhaps the last, which adds a name that the program does not
declare, so the search ends within one step more than the program has
structs. A search that runs out of steps rejects the struct it is at, so
the check never accepts a field it has not searched to the end.
:::

:::readable MojoGrimoire.Check.withOptionalValues MojoGrimoire.Check.optionalCycle
*Rule: an optional field of the same struct.* An `Optional` holds its value by value, so a
struct with an `Optional` of itself among its fields, or that reaches itself through
several structs and an `Optional`, has no size and is rejected as recursive. A `List`
of the struct is no such field, since the elements of a list lie elsewhere.
:::

```pins
MojoGrimoire.Check.throughList 11354179720893217571

MojoGrimoire.Check.successors 1646081707689458461

MojoGrimoire.Check.elemBase 7051451224113537601

MojoGrimoire.Check.reentered 3482817050800954379

MojoGrimoire.Check.cycleThrough 2982857330405704427

MojoGrimoire.Check.copyCycle 15395774796861061107

MojoGrimoire.Check.leadsToDeinit 13957239654415254247

MojoGrimoire.Check.deinitCycle 9920716309028177788

MojoGrimoire.Check.withOptionalValues 13396685891020084474

MojoGrimoire.Check.optionalCycle 6411062494430646835
```
