import VersoManual
import MojoGrimoire.Check.Shape
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Shape`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Declaration shapes: readable blocks" =>

:::moduleDocs
:::

The conventions the parameters of each declaration may have, checked on
the declaration alone, before its body.

:::readable MojoGrimoire.Check.checkFunctionName MojoGrimoire.Check.checkOuts MojoGrimoire.Check.checkConventions (pin := MojoGrimoire.Check.methodOnlyOperator)
*Rule: free functions and conventions.* A free function named `__init__`,
`__deinit__`, `__del__` or an operator name reserved for methods
(`methodOnlyOperator`) gives `notAMethod`. The name is checked at the
declaration or first lookup, before the parameters, result and body.
A function or a method has at most one
`out` parameter, its result or its receiver, and a free function has no
`deinit` parameter: only a method's `self`, and a later parameter of its
struct's type, may be `deinit` (`checkMethodShape`). A free function's
`out` parameter named `self` is outside the subset
(`MojoGrimoire.Parse.Subset`), so validation never sees it.
:::

:::readable MojoGrimoire.Check.checkMethodShape MojoGrimoire.Check.initReceiver MojoGrimoire.Check.checkInitShape
*Rule: methods and initializers.* A method of the struct $`S` has a first
parameter `self` of type $`S`, `read`, `mut`, `var`, `deinit` or `out`
($`\mathtt{invalidSelf}` otherwise). A method whose `self` is `out`
returns nothing ($`\mathtt{invalidReturn}` otherwise), and its self
argument is the parameter after `self`, which is there and of the type
$`S` ($`\mathtt{invalidSelf}` otherwise). A second `out` parameter is
`invalidConvention`, so a method whose `self` is `out` takes no later
one, and so is a later `deinit` one of another type than $`S`. An
initializer's first parameter is `out self` of type $`S`. It has no
value or reference result (`initReceiver`), and its other parameters have
the conventions of a free function's.
:::

:::readable MojoGrimoire.Check.checkDeinitShape MojoGrimoire.Check.checkDeinitDecls
*Rule: destructors.* A destructor, `__deinit__` or its older name
`__del__`, has one parameter, of the struct's type, passed `deinit` or
`var`, and no result, not even a reference to $`\mathsf{None}`. Its parameter may be named anything. A missing
`self` is `invalidSelf`, as is one of another type or another convention;
a second parameter is `arityMismatch` ($`\mathtt{invalidReturn}` a
result). A struct declares one destructor: a second declaration is
`duplicate`.
:::

```pins
MojoGrimoire.Check.checkFunctionName 6478413678005060552

MojoGrimoire.Check.methodOnlyOperator 14427092937551693376

MojoGrimoire.Check.checkConventions 744751437337314303

MojoGrimoire.Check.checkMethodShape 13812109426728040402

MojoGrimoire.Check.initReceiver 6918085413584399162

MojoGrimoire.Check.checkInitShape 2810631070992594880

MojoGrimoire.Check.checkDeinitShape 455376393059185080

MojoGrimoire.Check.checkDeinitDecls 8117805939116707894

MojoGrimoire.Check.checkOuts 3323942074103740561
```
