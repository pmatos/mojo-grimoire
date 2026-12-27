import VersoManual
import MojoGrimoire.Check.Elems
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Elems`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Elements of literals: readable blocks" =>

:::moduleDocs
:::

The elements of two kinds of literal, which the checking of expressions
(`MojoGrimoire.Check.Expr`) checks one by one: a literal with no type
expected that is the argument of `List[u](…)`, and a literal of any length
but 1 where an `Int` is expected. Each check is given the
checks of the expressions and places inside the literal (`Below`), so that
it stands apart from the mutual definition of the checks of expressions.

:::readable MojoGrimoire.Check.bareLiteral (pin := MojoGrimoire.Check.operation) (pin := MojoGrimoire.Check.settleOperands)
*Rule: a literal that is no operand.* A literal with no type expected
that initializes a value is built from its elements once they are all
evaluated, in their order: a late getter among them is called then, and
any other element copied then. So a getter's change invalidates a
reference into a list among the elements after it, but not one before
it: `var l = [xs[0], m[xs]]`, where the getter of `m` takes `xs` `mut`,
copies `xs[0]` before the getter appends to `xs`, while `var l = [m[xs],
xs[0]]` is rejected as $`\mathsf{invalidatedReference}`. A getter that
returns a reference is called in its turn, but the reference is read
only once its literal is built, so `var l = [gi[xs[0]], m[xs]]`, where
the getter of `gi` returns a reference to its index, is rejected too.
A literal that is an operand is built so by its operation.
:::

:::readable MojoGrimoire.Check.recheckElements (pin := MojoGrimoire.Check.lateLocs)
A bare literal or a literal passed to `len` takes its element type from
its first element. The places that element reads late, including the
origins of a returned reference and the operands of a deferred getter,
must remain valid through the other elements. The literal reads them
before the getter releases its operands.
:::

:::readable MojoGrimoire.Check.checkArrayLiteral MojoGrimoire.Check.movesLater
Such a literal of $`n` elements whose first element has the type $`u` has
the type of an array of $`n` elements of type $`u`, which must be a type
that can be declared; a literal that starts with the name of a type is
`noMatchingInit`, and one that starts with a method of a generic type without its
parameters is `arityMismatch`. Its other elements are checked as passed at that
type, its first element's late reads are checked again, and the literal
is then loaded. What its elements transfer moves last (`movesLater`), so
`[s^, s]` copies `s` before it moves.
:::

:::readable MojoGrimoire.Check.checkIterableElems
*Rule: the elements of an iterable literal.* The elements of a literal
$`[e^*]_{?}`, with no type expected, that is the argument of
$`\mathsf{List}[u](\ldots)`, or of an explicit initialization, are checked in order, each as passed to a
`var` parameter, a nested such literal's elements in turn. Each gives its
type, the places it reads late and the number of changes recorded when
its evaluation ends. A nested literal also contributes the places its
elements read late. In `[[w[0]], bump(w)]`, a call that changes the
list `w` invalidates the reference to its element. In
`[[w[0] + 1], bump(w)]`, the addition has already read that element.
`iterableLiteralTy` gives the literal's type from its elements.
:::

:::readable MojoGrimoire.Check.intMisfit MojoGrimoire.Check.readIntElems MojoGrimoire.Check.rejectIntElems
*Rule: the elements of a literal of $`\mathsf{Int}`s.* For a literal
$`[e^*]_{\mathsf{Int}}` of any length but 1, `intMisfit` gives the type
of its first element that is no $`\mathsf{Int}`, nor such a literal, each
typed in the type phase: a place by the `typePlace` it is given, a
nested literal by its own elements, and any other element by the check it
is given. `readIntElems`
then reads the elements as $`\mathsf{Int}`s passed `var`, a nested such
literal's in turn, and gives what each reads late. `rejectIntElems` runs
both for `rejectIntLiteral`, which reports the misfit as the rule of
expressions says.
In the type phase, which skips the failure of SIMD's constraint,
`rejectIntElems` passes.
:::

```pins
MojoGrimoire.Check.recheckElements 2603731694540836935

MojoGrimoire.Check.lateLocs 10143544242849282641

MojoGrimoire.Check.checkIterableElems 3118144150961763325

MojoGrimoire.Check.intMisfit 10982657571814998298

MojoGrimoire.Check.readIntElems 11613728679003242962

MojoGrimoire.Check.rejectIntElems 12801178213151419394

MojoGrimoire.Check.bareLiteral 6387820545415180273

MojoGrimoire.Check.operation 14275394822768336588

MojoGrimoire.Check.settleOperands 6514795425526002059

MojoGrimoire.Check.checkArrayLiteral 4715472804791515231

MojoGrimoire.Check.movesLater 11856188672508230340
```
