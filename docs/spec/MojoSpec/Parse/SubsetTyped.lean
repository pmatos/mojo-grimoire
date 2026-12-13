import VersoManual
import MojoGrimoire.Parse.SubsetTyped
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.SubsetTyped` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Members and calls that the types find: readable blocks" =>

:::moduleDocs
:::

Three constructs outside the subset need the types of the program: a use
of a member of `List` whose types this specification does not define
yet, a use of a member of an array that takes or gives a type this
specification does not define yet, or of a private member of an array,
and a call of a function that declares `raises` in a function that does
not. Each statement is inferred from the types of the variables declared
before it, and what inference makes of it tells the type of a member's
receiver and the method that an operator, a subscript, a test, a call of
a value, a construction or $`p \mathrel{+}= e` calls.

:::readable MojoGrimoire.Parse.unmodelledListMembers MojoGrimoire.Parse.raisingNames
*Definition: the members and the functions.* The members of `List` whose
types are not specified yet are those listed: methods that take or give
an optional value, an iterator, a hasher, a writer, a pointer, an
allocation or a closure, or that raise, and the private methods, fields
and parameters of the list.
A name that `List` lacks is no such member, and stays an unknown
attribute. The functions that may raise are those that declare `raises`,
each named with its struct when it is a method, and the $`k`-th
declaration of an overloaded name by the name of that overload.
:::

:::readable MojoGrimoire.Parse.TypedScope MojoGrimoire.Parse.TypedScope.raisingOf MojoGrimoire.Parse.TypedScope.raisingCall MojoGrimoire.Parse.TypedScope.memberOutside
*Definition: a call that may raise, and a member.* In a body that does
not raise, a call of a function or a method that declares `raises` is
outside the subset; of an overloaded name, only a call that resolves to
an overload that declares `raises` is. A call of a struct's name calls its initializer, which wins over
a function of that name, and a variable in scope hides a function. A
member of a receiver whose type is a list is outside the subset when it
is one of the members listed above, called or not, or is
$`\mathtt{\_\_init\_\_}` or $`\mathtt{\_\_deinit\_\_}` and not called.
So is a member of
an array that is one of the members of an array outside the subset,
named "the member $`m` of an array". Only the type of the receiver tells
such a member apart: a struct's member of the same name is part of the
subset, and so is one of a value whose type inference does not give. A
method of a struct
called on its receiver may raise.
:::

:::readable MojoGrimoire.Parse.TypedScope.rangeOutside MojoGrimoire.Parse.TypedScope.assigned
*Definition: an explicit initializer.* A call of `range` as the argument
of $`p.\mathtt{\_\_init\_\_}`, where $`p` is no list, is outside the
subset, as `range` is anywhere else. In the target of an assignment,
$`q.\mathtt{\_\_init\_\_}` and $`q.\mathtt{\_\_deinit\_\_}` of a list
$`q` stand for $`q`.
:::

:::readable MojoGrimoire.Parse.Place.typedOutside MojoGrimoire.Parse.Expr.typedOutside MojoGrimoire.Parse.Expr.listTypedOutside MojoGrimoire.Parse.Stmt.ownTypedOutside
*Definition: in an expression and a statement.* The first such construct
in an inferred expression is found in the order of its text: in a field
of a place, a subscript of a struct, whose getter it calls, a call, a
method, and the operands and elements within. A statement's own
expressions are walked, the target of an assignment included, but not
the blocks it holds. A target is
walked as `assigned` says, and a method's arguments as `rangeOutside`
says too.
:::

:::readable MojoGrimoire.Parse.foundTyped MojoGrimoire.Parse.Stmt.typedOutside MojoGrimoire.Parse.Stmt.blockTypedOutside
*Definition: in a block.* The statements are walked in the order of the
file, each before the statements it holds, and numbered as for the other
constructs. Each is inferred with the types in scope before it, which it
may extend; the condition of an `if` or a loop is inferred as a
condition, and its blocks statement by statement.
:::

:::readable MojoGrimoire.Parse.Declared.typedOutside MojoGrimoire.Parse.typedOutsideSubset
*Definition: in a program.* Each function, method, initializer and
destructor is walked as inference reads it, with its builtin type names
bound, the types a variable hides marked, `Self` resolved, and each
shadowing variable under its own name. The walk starts from the
parameters and reports the first construct at the line of its statement.
:::

```pins
MojoGrimoire.Parse.typedOutsideSubset 18053746213668090440

MojoGrimoire.Parse.Declared.typedOutside 10045410108384360841

MojoGrimoire.Parse.Stmt.blockTypedOutside 16060889229204227059

MojoGrimoire.Parse.Stmt.typedOutside 12160534019435554287

MojoGrimoire.Parse.foundTyped 10777154662167271852

MojoGrimoire.Parse.Stmt.ownTypedOutside 16228776841593356044

MojoGrimoire.Parse.Expr.listTypedOutside 12749647019827677862

MojoGrimoire.Parse.Expr.typedOutside 3496158439196781085

MojoGrimoire.Parse.Place.typedOutside 5531332778541871886

MojoGrimoire.Parse.TypedScope.memberOutside 9203894607791352765

MojoGrimoire.Parse.TypedScope.raisingCall 9313784494255414037

MojoGrimoire.Parse.TypedScope.raisingOf 4147166881947486558

MojoGrimoire.Parse.TypedScope 12494746932815404520

MojoGrimoire.Parse.raisingNames 3794981538030070965

MojoGrimoire.Parse.unmodelledListMembers 17394486073204527484

MojoGrimoire.Parse.TypedScope.rangeOutside 8027356016723519544

MojoGrimoire.Parse.TypedScope.assigned 6003875846584886795
```
