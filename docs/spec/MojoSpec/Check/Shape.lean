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

:::moduleDocs (fingerprint := "2373760850893535916")
:::

The conventions the parameters of each declaration may have, checked on
the declaration alone, before its body.

:::readable MojoGrimoire.Check.checkFunctionName MojoGrimoire.Check.checkConventions (fingerprint := "4770265215656434887")
*Rule: free functions and conventions.* A free function named `__init__`
or `__deinit__` is rejected before its body, as `notAMethod`: such a name
belongs to a method. A function or a method has at most one `out`
parameter, its result or its receiver, and only the `self` of
`__deinit__` may be `deinit`; a method may take a later `deinit`
parameter of its struct's type (`checkMethodShape`). A free function's
`out` parameter named `self` is outside the subset
(`MojoGrimoire.Parse.Subset`), so validation never sees it.
:::

:::readable MojoGrimoire.Check.checkMethodShape MojoGrimoire.Check.checkInitShape (fingerprint := "4959099799283618304")
*Rule: methods and initializers.* A method of the struct $`S` has a first
parameter `self` of type $`S`, `read`, `mut`, `var`, `ref` or `out`, never
`deinit` ($`\mathtt{invalidSelf}`). A method whose `self` is `out`
returns nothing ($`\mathtt{invalidReturn}` otherwise), and its self
argument is the parameter after `self`, which is there and of the type
$`S` ($`\mathtt{invalidSelf}` otherwise). A second `out` parameter is
`invalidConvention`, so a method whose `self` is `out` takes no later
one, and so is a later `deinit` one of another type than $`S`. An
initializer's first parameter is `out self` of type $`S`, it returns
nothing, and its other parameters have the conventions of a free
function's.
:::
