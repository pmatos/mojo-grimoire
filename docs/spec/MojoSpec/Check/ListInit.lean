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

:::readable MojoGrimoire.Check.finishRangeLoads
The getters among the arguments of `range` are called once all of them
are evaluated, and what each last uses is destroyed then.
:::

:::readable MojoGrimoire.Check.checkListSource MojoGrimoire.Check.misfitFirstIn (pin := MojoGrimoire.Check.iterableFits)
*Rule: the argument of a new list of elements of type* $`u`. The argument
$`e` is passed by `ref`, as `len` takes its list: a place is located, its
type must fit by `iterableFits`, and then it must be initialized; a call
that returns a reference and is a located operand is passed as a location,
and any other expression is checked as a value, whose type must fit.
A String on its own does not supply elements. For a String `s`,
`List[String](s)` fails and `List[String]([s])` gives a one-element list.
A literal with no type expected is checked as
the section on the elements of literals says (`checkIterableElems`), and
typed by `iterableLiteralTy`: Mojo infers its type while it looks for an
initializer, so a literal with no elements, or elements of different
types, also inside a nested literal, fit none. A place passed so that may
be changed, by the rule of `changedArgs` for a `ref` parameter, is
recorded as changed. The result is a $`\mathsf{List}[u]`.

An argument that fits no initializer is `noMatchingInit`
$`\mathsf{List}[u]` in the construction, and `noMatchingMethod` in an
explicit initialization. For a subscript read late, a literal that holds
no other literal, or one whose first element is a literal, that misfit comes before an implicit copy that the match
makes, but after an error in an element's own expression
(`misfitFirstIn`, `misfitBeforeCopies`). When the first element is an
$`\mathsf{Int}`, a literal after it is built first, so its copies come
before the misfit: `List[Int]([1, [r[c]]])` reports the copy of `c`.

A call $`\mathsf{range}(e^*)` as the argument, when the program declares no
function or struct `range` and no variable in scope is named `range`, is
the standard library's range, whose one to three arguments are
checked by `checkRange`. A function of the program named `range` is
typed as any other. A stored range supplies its elements in the same
way. A list can take only a range of integers of its own element type; a
range of floating-point numbers violates a constraint
(`violatedConstraint`). In particular, a range whose
arguments resolve to `Bool` is rejected before the numeric constraint
on the range would be checked. Storage used for the last time to
construct the range ends once its arguments are read (`wrappedDrops`).
A view also supplies its elements, which must be copyable.
:::

```pins
MojoGrimoire.Check.iterableFits 3687015029470469085

MojoGrimoire.Check.readInitReceiver 3787620052756284301

MojoGrimoire.Check.misfitFirstIn 6473136482855592900

MojoGrimoire.Check.checkListSource 15261915058369999857

MojoGrimoire.Check.finishRangeLoads 10973324292903529632
```
