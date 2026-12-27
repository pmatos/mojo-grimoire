import VersoManual
import MojoGrimoire.Check.SetterIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.SetterIndex` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Indices that a setter changes: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.requireLocatedIndex MojoGrimoire.Check.requireMutableIndex MojoGrimoire.Check.requireMutableIndices MojoGrimoire.Check.savedIndex (pin := MojoGrimoire.Check.setterParams?) (pin := MojoGrimoire.Check.locOf) (pin := MojoGrimoire.Check.requireMutableArg) (pin := MojoGrimoire.Check.argTurn) (pin := MojoGrimoire.Check.refElement) (pin := MojoGrimoire.Check.storedGetter) (pin := MojoGrimoire.Check.refGetter)
*Rule: an index that a setter changes.* A subscript of a struct that
declares `__getitem__` and `__setitem__`, stored back by its setter, may
be changed through each index that the setter takes `mut`. Such an index
must be one that may change. A literal of one $`\mathsf{Int}` is a value
built for it, a temporary, so it is rejected even when its element is a
place that may change: `bump(g[[k]])`. When the getter takes it by value and it is
itself such a subscript, which gives no reference into its receiver, it
is stored back in turn by its own setter: its receiver must be a place
that may change, and so must each index that its own setter takes `mut`,
at any depth, unless its getter returns a reference that may be changed
through, which the index changes: `bump(g[rg[k]])` runs where the getter
of `rg` returns a reference to its index `k`, a place that may change,
whatever `rg` is. An index that an assignment such as `g[h[rg[f(k)]]] += 1`
evaluates once and keeps, here `f(k)`, is a temporary: a setter may not take it
`mut`, and a reference into it may not be changed through (`savedIndex`). So `bump(g[gr[k]])` runs where the getter of `g` takes its
index by value, its setter takes it `mut`, `gr` may change and its setter
takes `k` `ref`, even when `k` is a `read` parameter; it is rejected as
$`\mathsf{immutablePlace}` when `gr` may not change, or when the setter
of `gr` takes `k` `mut`. Any other index, such as a place or a reference
that a call gives, must be located somewhere that may change: a place
that may not, or a reference into one, is $`\mathsf{immutablePlace}`,
and so is a value built for it, a temporary.
:::

```pins
MojoGrimoire.Check.requireLocatedIndex 15619022622267249962

MojoGrimoire.Check.requireMutableIndex 11460929273380058049

MojoGrimoire.Check.requireMutableIndices 4161934715126474040

MojoGrimoire.Check.setterParams? 8288949114964619254

MojoGrimoire.Check.locOf 18007300832153335549

MojoGrimoire.Check.requireMutableArg 5768506084584153655

MojoGrimoire.Check.argTurn 3445659444124996397

MojoGrimoire.Check.refElement 15432949809608439029

MojoGrimoire.Check.savedIndex 17500158367238102697

MojoGrimoire.Check.storedGetter 7280458199902601687

MojoGrimoire.Check.refGetter 5487071826335855812
```
