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
implicit copy or an error of its tier, their matches without copies. So every argument is checked
once at each level of a nesting of calls, except the elements of a literal
argument, and a call of a method on a place that holds an index, which may
be checked again by reference at each level.

:::readable MojoGrimoire.Check.deferredError MojoGrimoire.Check.deferMatch MojoGrimoire.Check.deferMatch? MojoGrimoire.Check.retryCopies MojoGrimoire.Check.tierLast MojoGrimoire.Check.misfitBeforeCopies MojoGrimoire.Check.listIndexOrder MojoGrimoire.Check.elementCallee MojoGrimoire.Check.asElement MojoGrimoire.Check.deferList?
*Rule: a failed match waits.* When the match of an argument fails with an
error of a later pass, that error is reported. When it fails in the type
pass, the argument's own expression is first typed, if it was not yet,
and an error found so is reported first; then an implicit copy, or an
error of its tier, is matched again with the checks of copies off, and a
misfit found so takes its place; then the arguments after it are
checked, and an error found so is reported first. A match tried again
so does not try its own inner matches again. An argument with nothing
after it, such as an index, an operand or an element of a literal,
reports its match's error at once, except an operand that is a literal
initializing a $`\mathsf{Bool}` that no initializer of it takes, which is
matched again with copies off as above, so that `bs == [[1], [x]]` is a
`typeMismatch`. A copy, or an error of its tier, in a literal on the
right of an operator comes once all its elements are typed, so
`xs == [r[p], nope]` reports the unknown name. An element of a literal is not matched again:
the literal that holds it is, as a whole. Of the elements of a literal
that stands, only a literal stands too (`asElement`). The elements of a literal passed
to $`\mathsf{len}` are all matched before an error of the tier of copies is
reported (`tierLast`). A literal as the index of a list or range fits no
`__getitem__`, and that misfit comes before the copies that its match
makes, but after an error in an element's own expression, such as a copy
that a call inside it makes (`listIndexOrder`, `misfitBeforeCopies`). An index of an array, or
of another type, keeps its elements' copies first.
:::

:::readable MojoGrimoire.Check.lateCheck MojoGrimoire.Check.lateArg MojoGrimoire.Check.withoutCopies
*Rule: a subscript read late waits.* A subscript `r[i]` of a struct that
declares both a getter and a setter is read only when the operation that
takes it is done, so its getter is called then. An implicit copy that
passing `i` to the getter makes, or a conversion of `i` to the getter's
parameter type available only to a function name, waits as a failed match of that operation does.
So in `f(r[p], nope)`, `r[p] + nope` and `print(r[p], nope)`, where the
getter takes `p` by a copy that is not allowed, the unknown name is
reported. A misfit of the value itself with its parameter, a fill that
is not of a literal type included, comes before that copy too (`lateArg`). Such a copy or mismatch in a call inside `i`, as
in `f(r[g(p)], nope)`, is reported at once. So is one in the left operand of `and` or `or`, in a
value that initializes a variable, and in the subscript of a struct with no
setter, which are read in turn. So is one that is an element of a literal,
where the literal initializes a variable, a place assigned to or a
function's result whose type is known before it: `var y: List[Int] =
[r[p], nope]` reports the copy. A literal that gives a variable its type,
and one passed to a function, wait: `var y = [r[p], nope]` and
`f([r[p], nope])` report the unknown name. An argument passed `ref` as
the index of a late getter is evaluated in its turn instead
(`takenInTurn`), so that what its getters change is changed before the
later operands are located.
:::

:::readable MojoGrimoire.Check.copyTier MojoGrimoire.Check.misfitRest MojoGrimoire.Check.argRest MojoGrimoire.Check.misfitsInTurn
*Rule: what comes after an argument.* After a failed match, the own
expressions of the later arguments are typed; when the error is an
implicit copy, or a literal passed to a $`\mathsf{Bool}` or to a `ref` view that no
initializer takes, or a rejected cycle that a copy finds, or a
function value requiring a conversion available only to a name, which come in the same
tier, the later
arguments are also matched with the checks of copies off, so that a
later misfit comes before it. The elements of
a literal are checked in their own order, with nothing after them.
Arguments that have turns are matched in the order of the parameters
(`misfitsInTurn`): first by their types, then by the copies that they need.
:::

:::readable MojoGrimoire.Check.resultError MojoGrimoire.Check.unindexed MojoGrimoire.Check.methodRef MojoGrimoire.Check.copiesRef MojoGrimoire.Check.resultArg MojoGrimoire.Check.valueArg
*Rule: the copy of a returned reference, as an argument.* A call that
returns a reference, passed as a value, has the copy of the value it
returns as part of its match: its type's misfit comes before its copy,
and both wait as a failed match does. A call of a function, or of a
method on a place that holds no index, whose signature returns a
reference that stays live, is checked by reference once and its result
is then copied.
Any other call is checked as a value, and when the copy of the value it
returns fails and its callee may return a reference, it is checked again
by reference. With nothing after it, the argument is checked as
`resultCopyLast` says.
:::

:::readable MojoGrimoire.Check.lateMutArg
*Rule: a subscript read late passed `mut`.* A subscript of a struct that
declares `__getitem__` and `__setitem__` passed `mut` is the temporary
that its getter returns, which the setter stores back once the call is
done. The getter's result must be bound to the parameter's type. Its
receiver must be a place that may change (`immutablePlace`): where the
getter returns a reference into it, here, as for a place passed `mut`;
where a setter stores the element back, only when the setter is called,
once the whole call matches, so that a misfit of this argument, or of a
later one, comes first: with `def g(mut x: String, y: Int)`, `g(s[0], 3)`
on an immutable `s` whose getter gives an $`\mathsf{Int}` is a type
mismatch. Each misfit waits as a failed match does, so an unknown name in a
later argument comes first. The places it reads are read late, as those of
its index are. An index that the setter takes `mut` is checked when the
setter is called (`recheckBack`).
:::

:::readable MojoGrimoire.Check.passExprArg MojoGrimoire.Check.passTransferArg (pin := MojoGrimoire.Check.storedGetter)
*Rule: passing a value or a transfer.* A quoted literal fits an
overload only where it converts to the parameter's type, and nothing may
be passed `out`. An operand located
somewhere and taken by reference is checked where it is located and must
fit, and passed `mut` it must be a place that may change, before its
type fits, and a view passed `mut` must be a variable, but a subscript read late, not taken in its turn (`argTurn`),
whose getter returns a reference that may not be changed through, such as
one into a temporary index: its setter stores it back, as `lateMutArg`
says, so `bump(gr[[k]])` and `bump(gr[3])` run where the getter of `gr`
returns a reference to its index, taken `ref`, while they are
$`\mathsf{immutablePlace}` when `gr` may not change. Taken in its turn, as
the index of a getter that takes it `ref`, it stays a reference: with the
setter of `ri` taking that index `mut`, `ri[gr[[k]]] = 5` is
$`\mathsf{immutablePlace}`. Any other operand is checked as a value, with a
function name converted to the parameter’s type when possible, and passed `mut` it is rejected once its
own checks pass, but a subscript read late, which is a temporary that its
setter stores back (`lateMutArg`), unless it is built in its turn into a
value of its own (`argTurn`): with the getter of `mx` taking its index
`ref` and its setter `mut`, `mx[m[ys]] = 1` is rejected. A transfer `q^` is checked as a transfer of `q`, and
passed `mut` it is a value that cannot change, also where $`q` is a field of
what a call gives. As $`q` moves last, it must
still be initialized once every operand is checked: in `s[k^] += 1`, where
the getter takes its key `var`, the getter uses $`k` up, and the setter's
transfer of it is a use of an uninitialized value. Where the parameter takes
only a literal, an operand of another type is a type mismatch
(`staticArg`). Each of these misfits waits as a failed match does.
:::

```pins
MojoGrimoire.Check.deferredError 8016877606664358449

MojoGrimoire.Check.deferMatch 2762260617137535264

MojoGrimoire.Check.deferMatch? 6552760338032138427

MojoGrimoire.Check.retryCopies 4098398614648045023

MojoGrimoire.Check.misfitBeforeCopies 1756574267190778381

MojoGrimoire.Check.listIndexOrder 9184315583228339266

MojoGrimoire.Check.tierLast 5098890739497840375

MojoGrimoire.Check.deferList? 10518887661903442553

MojoGrimoire.Check.elementCallee 2344616767401427606

MojoGrimoire.Check.withoutCopies 14071485727473816382

MojoGrimoire.Check.lateArg 5512102194980438669

MojoGrimoire.Check.lateCheck 8032553755557381742

MojoGrimoire.Check.copyTier 12411026086866433711

MojoGrimoire.Check.misfitRest 6178303394632478635

MojoGrimoire.Check.argRest 10373495124954557648

MojoGrimoire.Check.resultError 16375756102398648283

MojoGrimoire.Check.resultArg 11532856226306515431

MojoGrimoire.Check.valueArg 16815613488020204733

MojoGrimoire.Check.passExprArg 4023178183974716940

MojoGrimoire.Check.passTransferArg 14089963989806505051

MojoGrimoire.Check.unindexed 2168672732103228774

MojoGrimoire.Check.methodRef 1250395780676771356

MojoGrimoire.Check.copiesRef 4422925285859447451

MojoGrimoire.Check.asElement 6363803633197681639

MojoGrimoire.Check.lateMutArg 7533819709819732968

MojoGrimoire.Check.storedGetter 7280458199902601687

MojoGrimoire.Check.misfitsInTurn 12889869410450033870

```
