import VersoManual
import MojoGrimoire.Elab.TryEarly
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.TryEarly`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Statements that may raise: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.callRaises MojoGrimoire.Elab.methodRaises MojoGrimoire.Elab.conditionRaises MojoGrimoire.Elab.subscriptRaises MojoGrimoire.Elab.operatorRaises MojoGrimoire.Elab.exprRaises MojoGrimoire.Elab.exprsRaise MojoGrimoire.Elab.placeRaises MojoGrimoire.Elab.stmtRaises MojoGrimoire.Elab.blockRaises
*Definition: what may raise.* A call may raise when it calls `raise`, a
function, a method or an initializer declared `raises`, or one of the
library's functions that does: reading a number from a text, and `format` or
`ord` of a text that is no literal. A method call may raise when a struct declares a
method of that name that raises, or when it is `index` of a list, the next
element of an iterator or the exchange of two elements. A call of a function
value may raise when its type says so. A condition may raise when some
struct declares a `__bool__` that raises, a subscript when one declares such a
`__getitem__`, `__setitem__`, `__getattr__` or `__setattr__`, and an operator when one declares any other
such special method. `__enter__` and `__exit__` do not count, since only a
`with` calls them. An expression, place, statement or block may raise when
one of its parts may.

Each statement that may raise keeps what its handler uses (`edgeBlock`), so a
value that only the handler uses dies right after the last such statement on
each path. In

```
var x = T(1)
try:
    check(b)
    print("t2")
except:
    use(x)
```

$`x` dies right after `check(b)` returns, before `print("t2")`.
:::

:::readable MojoGrimoire.Elab.isDrop MojoGrimoire.Elab.dropOf
*Definition: the statements that destroy.* The explicit form of a program
destroys a value by a statement of its own, which names the value's slot.
:::

:::readable MojoGrimoire.Elab.spareFor MojoGrimoire.Elab.spareFor_congr
*Definition: values a `finally` keeps.* In a `try` inside the protected
body of a `finally`, the handler does not start by destroying a value
that the `finally` still uses: that value dies after the `finally` runs.
Only which values the `finally` uses matters, not their order.
:::

```pins
MojoGrimoire.Elab.spareFor_congr 14313079684200060745

MojoGrimoire.Elab.spareFor 9208608381405880779

MojoGrimoire.Elab.callRaises 15301574871439957508

MojoGrimoire.Elab.methodRaises 12292351784269685681

MojoGrimoire.Elab.exprRaises 9573980362378825957

MojoGrimoire.Elab.exprsRaise 4391646946306946221

MojoGrimoire.Elab.placeRaises 17345896161852155724

MojoGrimoire.Elab.stmtRaises 9111704951829058016

MojoGrimoire.Elab.blockRaises 14754762948397140266

MojoGrimoire.Elab.isDrop 111388403712458260

MojoGrimoire.Elab.conditionRaises 193440230610996674

MojoGrimoire.Elab.subscriptRaises 6542881036104320607

MojoGrimoire.Elab.operatorRaises 4802590954866382211

MojoGrimoire.Elab.dropOf 1325903504683265944
```
