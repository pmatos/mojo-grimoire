import VersoManual
import MojoGrimoire.Check.Values
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Values`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Values of statements: readable blocks" =>

:::moduleDocs
:::

The values that statements use, each checked before the statement that
uses it: an expression used as a value, a value that `print` writes, a
value that initializes a variable, a place assigned to or a function's
result, and the value that `return` gives back. The rules of the
statements themselves follow in the next section.

:::readable MojoGrimoire.Check.checkExpr
*Definition: an expression's type.* An expression used as a value is
checked by `checkExprAs`, not as a reference, and has the type it gives.
:::

:::readable MojoGrimoire.Check.checkPrintArg MojoGrimoire.Check.printedNames? (pin := MojoGrimoire.Check.printable)
*Rule: printing.* `print` takes string literals and writable values
(`printable`), including stored Strings, and instantiates their writers
(`checkWriters`). Other values give `notPrintable`.
After checking its indices it reads a place by reference, so a list can
be printed from a `read` parameter or a reference. It checks every other
argument as an expression. A call returning a reference supplies the
value it points to without copying it. The drops of a literal argument
are checked once the operands are read, when the literal is built and
before `print` writes
(`checkPrintLiteralDrops`). An empty literal that leaves the argument
pack unresolved gives `typeMismatch` (`unresolvedPrint`), and so does the name
of several functions, which nothing here chooses from (`unsettled`). The arguments'
own expressions are typed first. For example, `print([], zz)` reports
an undeclared `zz`. Literal elements move when their literal is built,
after the arguments have been evaluated (`checkPrintMoves`).
A method of a value that is named without a call is one such name. In the hole of a
t-string it has the error that it has as a value (`referenceError?`).
A view that is printed is read where it stands. What stands in the hole of a
t-string is an argument of its initializer: a value that cannot be written is
`noMatchingInit` there, and a function without its parameters in brackets `arityMismatch`. A list literal of
names of types, `print([Int])`, is `typeMismatch`, and `notPrintable` when the
first of them is a generic type without its parameters.
:::

:::readable MojoGrimoire.Check.checkBetween
*Rule: what stands between printed values.* The `sep` and the `end` of a `print` are
checked after the printed values. A method of a value named without a call is a
`typeMismatch` there.
:::

:::readable MojoGrimoire.Check.argOwn MojoGrimoire.Check.valueOwn MojoGrimoire.Check.checkInitValue (pin := MojoGrimoire.Check.rangeIndexed)
*Rule: initializing values.* A value that initializes a declared variable,
a place assigned to, or a function's result must have its type, to which
a function's name converts as `valueAt` says. A literal's elements
convert first, one at a time (`convertLiteral`), and a literal of which
a list or an array type is expected builds the literals among its
elements in their turn
(`standingLiteral`, `standingLocs`). A literal
$`[e^*]_{?}`, which has no list or array expected, where that
type is neither, such as a struct or a $`\mathsf{Bool}`, is
`noMatchingInit` of that type once its elements' own expressions are typed:
Mojo calls the type's initializer with the elements and the keyword
`__list_literal__`, which none takes. A call that returns a
reference to a value that is not implicitly copyable reports a type that
does not fit before its copy (`misfitFirst`), and so does any other value; when that misfit is found, the value's own expression is
typed first (`valueOwn`), its copies included: a literal with no type
expected in full, and any other value as an argument's (`argOwn`), a
call by reference, and any other argument as its own expression, but a
place through a struct's getter. A range element and its integer
lanes still type their indices here. A subscript of
a struct that has a setter and no getter is `missingMethod` of its
getter, before its index and the arguments after it. A literal
$`[e^*]_{\mathsf{Int}}` of any length but 1 initializes an
$`\mathsf{Int}`, and is rejected by `rejectIntLiteral` as an initializer
of the type reports it. An assignment of either literal
types its place first.
In the type phase, which skips that literal's failure, it initializes the
value with no other check.
A variable whose value is a view is bound as a reference to the elements
that the view shows.
A pointer that does not convert has the error that the rule on such pointers
gives.
:::

:::readable MojoGrimoire.Check.rejectRaisingHole
*Rule: a subscript in a t-string that may not raise.* A t-string is made
where it stands. So a late getter in it that raises, where nothing may
raise, is `raisingCall` after the errors of what stands before it in the
`print` and those inside its own subscript, and before the errors of what follows.
:::

:::readable MojoGrimoire.Check.checkReturnValue
*Rule: returned values.* `return x` copies the variable $`x`
implicitly, whether or not the function owns it, so a type that is not
implicitly copyable is `implicitCopy`; any other returned expression is
checked as an expression, so a place is copied implicitly.
:::

```pins
MojoGrimoire.Check.checkExpr 17132169729509058810

MojoGrimoire.Check.checkPrintArg 7089668833891850484

MojoGrimoire.Check.printable 16998723516152850837

MojoGrimoire.Check.argOwn 3583634688912278876

MojoGrimoire.Check.valueOwn 13818742343602425952

MojoGrimoire.Check.checkInitValue 17733728072204675899

MojoGrimoire.Check.rangeIndexed 14575964578788004778

MojoGrimoire.Check.checkReturnValue 13867241449572130546

MojoGrimoire.Check.printedNames? 733389563894976557

MojoGrimoire.Check.checkBetween 16585302634764507599

MojoGrimoire.Check.rejectRaisingHole 13830858968608588556
```
