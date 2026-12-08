import VersoManual
import MojoGrimoire.Interp.Prepare
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable block of the section that renders
`MojoGrimoire.Interp.Prepare` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Preparing call arguments: readable blocks" =>

:::moduleDocs (fingerprint := "1535332966967351706")
:::

:::readable MojoGrimoire.Interp.prepareArg (fingerprint := "1535332966967351706")
*Definition: preparing an argument.* Preparing each argument preserves
its evaluation order. For an owned argument, a place is located, a late
getter stays pending, and a transfer `p^` waits as `move p`. Any other
argument yields its result directly in the argument evaluator's frame. A
returned reference becomes a located operand, and a value becomes an
immediate operand. Both stay marked for copying at the usual load point.
An owned argument is copied, or its transfer moved, when the arguments
are loaded. A `read`, `ref` or `mut` argument that is a transfer borrows
its place, located at once. Passing a value by reference gives it a
temporary slot. A literal argument that the explicit form wrapped with
the drops its build makes stays a pending literal: its elements are
located, and the literal is built, and those places dropped, when the
arguments are loaded. A borrowed integer literal receives its copy after
the remaining arguments have been evaluated.
:::
