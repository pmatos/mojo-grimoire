import VersoManual
import MojoGrimoire.Elab.LiveStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.LiveStmt`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The live slots of a statement: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.edgeOf MojoGrimoire.Elab.Slots.armParts MojoGrimoire.Elab.heldBy MojoGrimoire.Elab.withHeld MojoGrimoire.Elab.raiseCall MojoGrimoire.Elab.liveStmt MojoGrimoire.Elab.liveBlock
*Definition: liveness.* A slot is live at a point when a path from there
uses it before defining it again. Liveness runs backwards:

- a declaration, with or without an initial value, or an assignment to a
  whole slot, defines the slot and the assigned parts below it, so they
  are live before only if the value uses them; an assignment to an
  assigned part uses its variable and the assigned parts above it;
- an assignment to another part of a slot uses the slot;
- an expression uses what it uses, but one on a line of its own that is a
  place uses only what locating it reads (`locatedUses`); a discard
  $`\_ = e` or a `print` uses what its expressions use;
- a `ref` binding uses what its expression evaluates, but not a bare or
  field place it only locates, so a place whose last use came earlier dies
  there even when an unused reference is bound to it; a place reached
  through an element of a list or an array is read by the subscript that
  locates it, and a place reached through `p^.f` reads `p`;
- before an `if`, the slots its test uses and those live at the start of
  either branch that can run (`armsRun`) are live: a literal condition
  rules one branch out, and a handler starts from the statements of the body
  that raise, each of which needs what it needs;
- before a `while` whose test is a literal that is never true, the slots live
  after it alone: its body does not run, so a value that only the body names dies
  at its last use before the loop;
- before any other `while`, the slots its test uses, those live after it, and those
  live at the start of its body when those two are live at its end; when the
  test is a literal that is never false, only a `break` leaves the loop, so
  those live after it count only where a `break` is: before
  `while True:` with the body `t = T(2)` and `break`, the old value of `t` is
  dead even when `t` is read after the loop;
- before a `return`, the slots its value uses (`retUses`) and those live
  where it goes, but those its value replaces (`Slots.atReturn`): out of the
  function, the kept slots, and in the protected body of a `finally`, those
  live at the start of the cleanup when the `return` goes on after it;
- before a `break`, the slots live after the innermost loop, and before a
  `continue`, those live at the end of its body; when a cleanup lies on the
  way, those live at the start of the cleanup when that way goes on after it;
- before a `raise`, the slots its value uses and those live where its
  error goes (`Slots.raiseDest`): out of the function, the kept slots but
  the value an initializer would have returned; in the protected body of
  a `try`, those live at the start of the handler; in that of a `finally`, those live at the start of the
  cleanup when the error goes on after it; in an `else` clause, those live
  where an error of the whole `try` goes.

A slot destroys the assigned parts it still holds when it dies. So where a
slot dies, at a simple statement, at a `return`, at the start of a branch
or of a loop's body, or after a loop, each assigned part below it that the
statement does not define is live before (`heldBy`, `withHeld`): a path
that leaves a part's old value in its variable until the variable dies
keeps that value until then, and it dies with the variable. An
assignment to a slot whose value reads the slot's old value destroys that
value at the store, so the parts below the slot are live before it too.
The head of a `try` or of a `finally` holds no part for its handler or
cleanup, since those start from inside the body, and an error that leaves an
initializer ends the fields of `self` one by one, so it holds none of
them either (`Slots.armParts`).
To find these parts at a simple statement, first take the slots it uses,
including uses through references, and the slots it carries through from
those live after it. Of these, only the slots it uses can die there.

For the loop, one pass through the body gives the liveness of whole
slots: the body's liveness keeps each slot live after it, or removes it,
or adds it, whatever else is live. The parts that a slot dying at the loop
holds are then added to what is live after the body, and a second pass
carries them through it.
A `break` goes on with the slots live after the innermost loop, and a
`continue` with those live at the end of its body, in each pass: the
slots the test uses and those live after the loop, and in the second pass
the held parts too. That gives the same head as the loop's own, since the
body adds the same slots whatever is live at its end and at its
`continue` statements.
:::

```pins
MojoGrimoire.Elab.liveBlock 6647219039567389958

MojoGrimoire.Elab.liveStmt 8873893548474707565

MojoGrimoire.Elab.raiseCall 17328561129652324419

MojoGrimoire.Elab.withHeld 2521518291255979050

MojoGrimoire.Elab.heldBy 12886121084249346934

MojoGrimoire.Elab.edgeOf 17984563545541838439

MojoGrimoire.Elab.Slots.armParts 17626291964317164398
```
