import VersoManual
import MojoGrimoire.Check.Range
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Range`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The arguments of range: readable blocks" =>

:::moduleDocs
:::

A list construction and a `for` loop take the same one, two or three
arguments of `range`. Their types are resolved before any are read.

:::readable MojoGrimoire.Check.typeLiteral MojoGrimoire.Check.typeRangeArgs
*Typing the arguments of `range`.* The integer form takes `Int`
arguments. An open literal also fits when every element that is not
itself a literal has type `Int`, at every depth. In the first argument
neither the literal itself nor the first element at any depth may be
empty. The length of a literal that fits is checked at instantiation.
:::

:::readable MojoGrimoire.Check.readRangeArgs
*Rule: reading the arguments of `range`.* The arguments are then read in
order as arguments passed to `read` parameters, and an open
literal's elements in turn: a place once the `checkIndices` it is given
has checked its indices, and any other argument by the check it is given.
An error of the instantiation phase is recorded (`lateErrors`), and the
arguments and elements after it are still read, so that `checkRange`
reports the passes in Mojo's order. A literal of the wrong length
is recorded even when its elements are Boolean.
:::

:::readable MojoGrimoire.Check.boolForm MojoGrimoire.Check.boolRange
*Boolean arguments.* If the first argument is a `Bool` or an open
literal of Booleans, the other arguments may take the same form or
consist of integer literals, including an empty literal. Then the
arguments resolve to a range of Booleans. A typed list, even when
empty, does not fit an open literal.
:::

:::readable MojoGrimoire.Check.RangeUse MojoGrimoire.Check.checkRange MojoGrimoire.Check.checkCursor
*Using a range.* A missing or fourth argument or a set of arguments
that fits neither form gives `noMatchingInit`, after every argument
has been typed. A list requires an integer range and element type
`Int`. Its own misfit gives `noMatchingInit` for `List[T](…)`, or
`noMatchingMethod` for an explicit `xs.__init__(…)`.

Reading starts from the state before typing. Each earlier location
read late is checked again after the last argument. Uninitialized or
invalidated uses come before instantiation errors. A constant index
outside an array or an integer comes before a literal of the wrong
length, which gives `noMatchingInit`. Where their order depends on
optimization, the order with the index first is used. Next a Boolean
range in a `for` fails its numeric constraint, `violatedConstraint`.
For example, `range(True)` reaches that constraint in a loop but
`List[Int](range(True))` fails to match a list initializer first.
A negative constant index of a list fails as a call.

A cursor test reads the snapshot. Advancing also requires the cursor
to be mutable and gives the range's element type. A Boolean range binds
a Boolean when typing the body. For example, `var n: Int = i` in
`for i in range(True):` gives `typeMismatch` even in an uncalled
function, where the numeric constraint has yet to apply.
:::

```pins
MojoGrimoire.Check.boolForm 4317294061802899530

MojoGrimoire.Check.typeLiteral 11910344178136333133

MojoGrimoire.Check.typeRangeArgs 7018361427001564038

MojoGrimoire.Check.readRangeArgs 14161467223666262282

MojoGrimoire.Check.boolRange 17239640803182251590

MojoGrimoire.Check.RangeUse 724145945715225218

MojoGrimoire.Check.checkRange 14020483037527259356

MojoGrimoire.Check.checkCursor 9736194440578894482
```
