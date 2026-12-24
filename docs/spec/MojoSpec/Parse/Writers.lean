import VersoManual
import MojoGrimoire.Parse.Writers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Writers`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The writers of structs: readable blocks" =>

:::moduleDocs
:::

How a value of a struct that declares `Writable` is written.

:::readable MojoGrimoire.Parse.defaultParts MojoGrimoire.Parse.writerDecl MojoGrimoire.Parse.withWriters
*Rule: `Writable`'s default.* A struct that declares `Writable` and has no
`write_to` of its own takes `Writable`'s, which writes the struct's name
as its file gives it, with the values of its parameters if it has any, then, in parentheses and separated by `, `, each field's name, `=` and
the field's text: a String without quotes, a struct as it writes itself.
So with `struct In(Writable)` holding `n` and `struct S(Writable)` holding
`a: Int`, `b: Bool`, `s: String` and `i: In`, `print(S(1, True, "x",
In(2)))` writes `S(a=1, b=True, s=x, i=In(n=2))`, and an empty struct
writes `S()`. A type with cases writes its name, a dot, the name of the case and
what the case holds. Its writer calls its `write_to` when that fits `Writable`'s,
and otherwise writes the default: a struct whose `write_to` raises is
written as if it had none.
:::

```pins
MojoGrimoire.Parse.defaultParts 1118317997164127756

MojoGrimoire.Parse.writerDecl 381195626526046367

MojoGrimoire.Parse.withWriters 1655240674401063466
```
