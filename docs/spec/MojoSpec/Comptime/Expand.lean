import VersoManual
import MojoGrimoire.Comptime.Expand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Comptime.Expand`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The program without compile-time code: readable blocks" =>

:::moduleDocs
:::

A program with compile-time code stands for one without it.

:::readable MojoGrimoire.Comptime.withStrings MojoGrimoire.Comptime.checkDeclared MojoGrimoire.Comptime.declaredTypeError MojoGrimoire.Comptime.expand
*Rule: programs with compile-time code.* A program is valid when every
declaration is valid for all values of its parameters, no computation at compile
time fails in reached code, and each claim and each `comptime assert` that is
reached holds. All errors of the first kind come before the others, and those of
types among them can come before a syntax error. Such a
program runs as the program does that expansion gives, which has no
compile-time code.
:::

```pins
MojoGrimoire.Comptime.withStrings 17695309885062924607

MojoGrimoire.Comptime.checkDeclared 614082195418167239

MojoGrimoire.Comptime.declaredTypeError 13743443226589463325

MojoGrimoire.Comptime.expand 17709519604320881024
```
