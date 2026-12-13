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

:::readable MojoGrimoire.Check.recheckElements (pin := MojoGrimoire.Check.lateLocs)
A bare literal or a literal passed to `len` takes its element type from
its first element. The places that element reads late, including the
origins of a returned reference and the operands of a deferred getter,
must remain valid through the other elements. The literal reads them
before the getter releases its operands.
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
MojoGrimoire.Check.recheckElements 1428140791131989837

MojoGrimoire.Check.lateLocs 16580173237765221544

MojoGrimoire.Check.checkIterableElems 4412440632698914871

MojoGrimoire.Check.intMisfit 11256327080005825536

MojoGrimoire.Check.readIntElems 14000520270473860005

MojoGrimoire.Check.rejectIntElems 13290577512010833513
```
