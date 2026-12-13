import VersoManual
import MojoGrimoire.Check.ListInit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.ListInit`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The argument of a new list: readable blocks" =>

:::moduleDocs
:::

The one argument of a new list is written $`\mathsf{List}[u](e)`, or
$`p.\mathsf{\_\_init\_\_}(e)` on a list $`p` of $`u`. The second form does
not initialize $`p`: it builds a new list of type $`\mathsf{List}[u]`, as
the first does, and gives it back. The two forms differ in the error of an
argument that fits no initializer of the list: a construction has no
matching initialization, and a method call no matching method.

:::readable MojoGrimoire.Check.readInitReceiver
*Rule: the receiver of an explicit initialization.* In
$`p.\mathsf{\_\_init\_\_}(e)`, a receiver $`p` with a subscript or a
transfer is evaluated, so it is read before the argument, and it is not
consumed. A variable, or a field of one, is not used: it may be
uninitialized.
:::

:::readable MojoGrimoire.Check.boolForm
*Definition: the Boolean form of arguments of `range`.* Each argument is a
$`\mathsf{Bool}`, or an open literal of such arguments. An argument after
the first may also be made of integer literals, and may be an empty
literal.
:::

:::readable MojoGrimoire.Check.rangeMisfit
*Rule: arguments of `range` that fit no list, in an explicit
initialization.* When the first argument is a $`\mathsf{Bool}`, and the
others have the Boolean form, the call of `range` resolves and the list
takes no such range: there is no matching method. Otherwise no form of
`range` takes the arguments, and there is no matching initialization.
:::

:::readable MojoGrimoire.Check.checkListSource
*Rule: the argument of a new list of elements of type* $`u`. The argument
$`e` is passed by `ref`, as `len` takes its list: a place is located, its
type must fit by `iterableFits`, and then it must be initialized; a call
that returns a reference and is a located operand is passed as a location,
and any other expression is checked as a value, whose type must fit. A
string fits no initializer. A literal with no type expected is checked as
the section on the elements of literals says (`checkIterableElems`), and
typed by `iterableLiteralTy`: Mojo infers its type while it looks for an
initializer, so a literal with no elements, or elements of different
types, also inside a nested literal, fit none. A place passed so that may
be changed, by the rule of `changedArgs` for a `ref` parameter, is
recorded as changed. The result is a $`\mathsf{List}[u]`.

An argument that fits no initializer is `noMatchingInit`
$`\mathsf{List}[u]` in the construction, and `noMatchingMethod` in an
explicit initialization.

A call $`\mathsf{range}(e^*)` as the argument, when the program declares no
function or struct `range` and no variable in scope is named `range`, is
the standard library's range, whose one to three arguments are
checked in Mojo's order of passes, as `rangeList` says; a
function of the program named `range` is typed as any other. First every
argument is typed, as the section on the arguments of `range` says
(`typeRangeArgs`), and an unknown name or a misfit of a call inside any
argument is reported at once. An argument that holds a
string or a call of `range` (`holdsStrOrRange`) is typed only in its
other parts, by `typeArg`, in the type phase, and a call, also one with
releases around it (`callForm`), is typed by reference, which leaves out
only the copy of the value it returns a reference to: Mojo reports that copy after the misfit, and the
copies inside the call before it. Then the arguments are a misfit when an argument is not an $`\mathsf{Int}`, holds a string or a
`range`, or is an open literal other than one of $`\mathsf{Int}`s at
any depth; when the first argument is an empty literal, or one whose
first element, at any depth, is an empty literal; when there are not one
to three arguments; or when $`u` is not $`\mathsf{Int}`. The error of a
misfit is `noMatchingInit` $`\mathsf{List}[u]` in the construction. In an
explicit initialization, a $`u` other than $`\mathsf{Int}` is
`noMatchingMethod`, and arguments of the wrong type are what `rangeMisfit`
says. In the state
before the typing, the arguments are then read as that section says
(`readRangeArgs`). The first use of an uninitialized or invalidated value comes
first, also among the places read late; then such a literal of
$`\mathsf{Int}`s, or an empty one, or one of the wrong length nested in
an argument, is `noMatchingInit`, as Mojo
fails only when it instantiates the call; then a constant index out of
range. Storage that the call of `range` uses for the last time ends once
its arguments are read, as the destructions around that call say
(`wrappedDrops`). `range` anywhere else is an unknown function, unless a variable
hides it: a range is not a value of its own, and such a program is
outside the subset.
:::

```pins
MojoGrimoire.Check.readInitReceiver 6760113957842122373

MojoGrimoire.Check.boolForm 12553422168102073937

MojoGrimoire.Check.rangeMisfit 9097634174293773127

MojoGrimoire.Check.checkListSource 7894611170049470444
```
