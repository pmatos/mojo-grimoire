import VersoManual
import MojoGrimoire.Check.InstCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.InstCalls`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The bodies that a statement runs: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.calleeBody MojoGrimoire.Check.instCall MojoGrimoire.Check.destructorOf MojoGrimoire.Check.dropCall
*Definition: calls that instantiate.* A call of $`f` instantiates the
function $`f`, the `__init__` that the struct $`f` declares, or the method
that $`f` names. In the type phase a use of an `@unavailable` function is
`unavailableFunction`, after the errors of its arguments. Destroying a value of a struct calls the destructor it
declares, `__deinit__` or its older name `__del__`, or else the destructor
that Mojo synthesizes, `__del__`; destroying a list or an array calls its elements'. The instantiation phase records each call
(`InstEvent`), and the order of the bodies follows them
(`MojoGrimoire.Check.checkInst`). A call of a function of the library records the
calls of C functions in it (`libraryCalls`).
:::

```pins
MojoGrimoire.Check.calleeBody 11644191655522312546

MojoGrimoire.Check.instCall 7181638684479453231

MojoGrimoire.Check.destructorOf 12049069016528788376

MojoGrimoire.Check.dropCall 7354439259909656252
```
