import VersoManual
import MojoGrimoire.Check.ArgOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of a call's errors: readable blocks" =>

:::moduleDocs
:::

A call's errors come in a fixed order: the own expression of every
argument first, then the number of arguments, then each argument's match
with its parameter, its type and mutability, and only then the implicit
copies. Each argument's own expression is checked once, where it stands,
and its error comes at once. Its match is checked there too, but when it
fails with an error of the type pass, the error waits for what comes after
the argument: the own expressions of the later arguments, and, for an
implicit copy, their matches without copies. So every argument is checked
once at each level of a nesting of calls.

:::readable MojoGrimoire.Check.deferredError MojoGrimoire.Check.deferMatch MojoGrimoire.Check.deferMatch?
*Rule: a failed match waits.* When the match of an argument fails with an
error of a later pass, that error is reported. When it fails in the type
pass, an implicit copy is first matched again with the checks of copies
off, and a misfit found so takes its place; then the argument's own
expression is typed, if it was not yet, and the arguments after it are
checked, and an error that either finds is reported first. An argument
with nothing after it, such as an index, an operand or an element of a
literal, reports its match's error at once.
:::

:::readable MojoGrimoire.Check.misfitRest MojoGrimoire.Check.argRest
*Rule: what comes after an argument.* After a failed match, the own
expressions of the later arguments are typed; when the error is an
implicit copy, the later arguments are also matched with the checks of
copies off, so that a later misfit comes before the copy. The elements of
a literal are checked in their own order, with nothing after them.
:::

:::readable MojoGrimoire.Check.resultError MojoGrimoire.Check.resultArg MojoGrimoire.Check.valueArg
*Rule: the copy of a returned reference, as an argument.* A call that
returns a reference to a value that cannot be copied implicitly, passed
as a value, is checked again by reference when its callee may return
one: its type's misfit then comes before its copy, and both wait as a
failed match does. With nothing after it, the argument is checked as
`resultCopyLast` says.
:::

:::readable MojoGrimoire.Check.passExprArg MojoGrimoire.Check.passTransferArg
*Rule: passing a value or a transfer.* A string literal fits no
overload, and nothing may be passed `out`. An operand located
somewhere and taken by reference is checked where it is located and must
fit, and passed `mut` it must be a place that may change. Any other
operand is checked as a value, and passed `mut` it is rejected once its
own checks pass. A transfer `q^` is checked as a transfer of `q`, and
passed `mut` it is a value that cannot change. Each of these misfits
waits as a failed match does.
:::

```pins
MojoGrimoire.Check.deferredError 9403583091720662195

MojoGrimoire.Check.deferMatch 12920631255495394634

MojoGrimoire.Check.deferMatch? 4370652881950769002

MojoGrimoire.Check.misfitRest 14567952675587039946

MojoGrimoire.Check.argRest 17907206454134014715

MojoGrimoire.Check.resultError 1121013974055405772

MojoGrimoire.Check.resultArg 11600244393248410034

MojoGrimoire.Check.valueArg 5270382149854448347

MojoGrimoire.Check.passExprArg 6390664326245810386

MojoGrimoire.Check.passTransferArg 17968217370179999534
```
