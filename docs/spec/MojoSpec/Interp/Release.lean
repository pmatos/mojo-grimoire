import VersoManual
import MojoGrimoire.Interp.Release
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Release`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Releases around an operation that is no call: readable blocks" =>

:::moduleDocs (fingerprint := "18012649915016616524")
:::

The releases around an operation that is no call.

:::readable MojoGrimoire.Interp.evalReleased (fingerprint := "18012649915016616524")
*Definition: releases around an operation.* An expression that is no call
or method call may hold places that die once its operands are read, before
it runs, places that die once it is done, and places that die after the
temporaries it borrows end. A copy runs the first group before it reads its
source, and the second and third after it; every other expression reads
itself first and then runs all three groups in that order.
:::
