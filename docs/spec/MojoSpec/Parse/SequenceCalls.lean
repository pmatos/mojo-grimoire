import VersoManual
import MojoGrimoire.Parse.SequenceCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.SequenceCalls` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Calls of sequence methods: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.runtimeIndex MojoGrimoire.Parse.unwrapIntLiteral MojoGrimoire.Parse.listSubscript (pin := MojoGrimoire.Parse.genericIndexArg) (pin := MojoGrimoire.Parse.intIndex)
*Definition: sequence calls.* The call `x.__hash__(hasher)` of a value whose
type declares no such method takes $`x` into the hasher (`hashingCall`). A range's `__getitem__`, an array's
`unsafe_get` and a pointer's `unsafe_offset` take a generic index. Each argument keeps the type
inferred without an expected type, but a number of another integer type
converts to $`\mathsf{Int}`, as in a subscript. A list's `index` accepts a
stop of type `None`. A literal `None` supplies the default. An expression
of that type runs for its effects before the search.
A call
`p.__getitem__(i)` of the getter of a list with one argument is the
subscript `p[i]`, and is checked and runs as the subscript does. With any
other number of arguments, the call fits none of the getter's overloads.
A list's `p.unsafe_get(i)` with an $`\mathsf{Int}` index names the same
element as the subscript. An index written as a literal of one
$`\mathsf{Int}`, `[e]`, is the $`\mathsf{Int}` `e`, at any depth.
A constant below zero after narrowing to $`\mathsf{Int}` still gives
an element reference. It stands as the one element of an integer
literal so that its bounds are checked only at run time. A call
with an index of another type stays a method call. In a call of any other
list method, the literals are those of `literalsInTurn`.
On an array, `p.__getitem__(i)` is the
subscript `p[i]` with an index that is read only when the program runs:
a constant index stands as the one element of an $`\mathsf{Int}`
literal, which is not computed beforehand, so one out of range fails as
the program runs. An array's `p.unsafe_get(i)` stays a call, its
arguments as they are with no type expected, since its parameter takes
any `Indexer` and no list literal converts to one, and so does the
argument of `concat` or `extend` except for a list literal, which is typed
against its parameter. Every other argument is typed against the parameter it is
passed to. Each argument is typed once.
`__getitem__` with one argument on a view is its subscript as well. So is `unsafe_get` with an
index of any integer type, but that the index is looked at only when the program runs.
:::

:::readable MojoGrimoire.Parse.sequenceMethodName
*Definition: names of sequence methods.* On a list, `extend` selects
its overload by the type of its argument. A list literal takes the
list's type. An array selects the span overload, whose name carries the
length. An `Int` selects the scalar overload on a list of `Int`s. A call
$`p.\mathtt{concat}(b)` on an array whose argument is an array of $`j`
elements, or a list literal of $`j` elements, is named with $`j`, since
its signature depends on it. A call of an array's `unsafe_get` is named
apart from a list's, since it gives a reference into the array where a
list's that stays a call gives a copy of its element. The name of a slice
records which of its parts have the type `None` (`sliceName`).
A comparison of a view, and its `copy_from`, are named apart when the other
operand is a list.
:::

```pins
MojoGrimoire.Parse.unwrapIntLiteral 6582148522568994485

MojoGrimoire.Parse.listSubscript 15854318292426978878

MojoGrimoire.Parse.runtimeIndex 1478008047156207039

MojoGrimoire.Parse.sequenceMethodName 4837326607410138203

MojoGrimoire.Parse.genericIndexArg 5120624866204708582

MojoGrimoire.Parse.intIndex 10743970903141799291
```
