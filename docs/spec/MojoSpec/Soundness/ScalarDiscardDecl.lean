import VersoManual
import MojoGrimoire.Soundness.ScalarDiscardDecl
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Running a typed discard" =>

:::moduleDocs
:::

A typed discard `_: T = e` declares nothing. It runs as `_ = e`, and `_: T` without a value runs nothing.

:::readable MojoGrimoire.Soundness.execStmt_discardDecl MojoGrimoire.Soundness.RunsStmt.ofSameExec MojoGrimoire.Soundness.execStmt_discardBlank MojoGrimoire.Soundness.execStmt_discardPlace MojoGrimoire.Soundness.RunsStmt.discardBlank MojoGrimoire.Soundness.RunsStmt.discardValue
Running `_: T = e` runs the discard `_ = e`, and running `_: T` does nothing, so the scope keeps its names. `_: T` runs as `pass`, and `_: T = p`, for a place `p`, as `p` on a line of its own; a statement that runs as one that keeps its scope keeps it too. When `e` is no place, its value is computed and destroyed. If that destruction changes no cell, the frame of the scope is preserved.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.discardPlace MojoGrimoire.Soundness.RunsStmt.discardElem MojoGrimoire.Soundness.RunsStmt.discardExpr MojoGrimoire.Soundness.RunsStmt.discardMutation MojoGrimoire.Soundness.RunsStmt.discardList
A place that is no element is only located, which reads nothing. An element of a list evaluates its index and may stop at an index out of bounds. A scalar expression, a `pop` of a list and a list literal are computed and their values destroyed. A `pop` changes only its list, and the other values are left untouched.
:::

:::readable MojoGrimoire.Soundness.checkedDiscardDecl MojoGrimoire.Soundness.checkedDiscardDeclStmt
A valid `_: T = e` or `_: T`, for a type that may be declared, reads the state. Its value is checked by reference, as `_ = e` is, and against `T`. In the fragment, every typed discard therefore keeps the scope, its names and the state of every variable.
:::

```pins
MojoGrimoire.Soundness.execStmt_discardDecl 17881208123451451686

MojoGrimoire.Soundness.RunsStmt.ofSameExec 10994486092789013262

MojoGrimoire.Soundness.execStmt_discardBlank 240552632635700422

MojoGrimoire.Soundness.execStmt_discardPlace 545647620768755588

MojoGrimoire.Soundness.RunsStmt.discardBlank 18252828567956859401

MojoGrimoire.Soundness.RunsStmt.discardValue 15916631476170224236

MojoGrimoire.Soundness.RunsStmt.discardPlace 3536900278888894486

MojoGrimoire.Soundness.RunsStmt.discardElem 3738430671979088463

MojoGrimoire.Soundness.RunsStmt.discardExpr 12995046753366831753

MojoGrimoire.Soundness.RunsStmt.discardMutation 3947632140447761743

MojoGrimoire.Soundness.RunsStmt.discardList 2269694936459689335

MojoGrimoire.Soundness.checkedDiscardDecl 16577677106396091557

MojoGrimoire.Soundness.checkedDiscardDeclStmt 11678824170682322258
```
