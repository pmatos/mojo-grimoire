import VersoManual
import MojoGrimoire.Parse.WriteTo
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.WriteTo`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Writer and hasher parameters" =>

:::moduleDocs
:::

A function may take a `Writer`, which in the subset is a `String`.

:::readable MojoGrimoire.Parse.writerMark MojoGrimoire.Parse.hasherTy MojoGrimoire.Parse.someName MojoGrimoire.Parse.someBounds? MojoGrimoire.Parse.someType MojoGrimoire.Parse.writerParams
*Definition: `Writer` and `Hasher` parameters.* A parameter's type may be `Some[K]`, a
value of some type that conforms to the trait `K`, or `Some[K & L]`, to both.
The type is then that of a type parameter that only the argument gives, by the
rules of the chapter on compile-time code. `Writer` and `Hasher` are read in
another way, and neither stands beside a second trait here. Since `String` is the only type of the subset that conforms to `Writer`, a
parameter of type `Some[Writer]` is a `String` parameter. So is one whose
type is a type parameter bounded by `Writer` alone, as in
`def write_to[W: Writer](self, mut w: W)`, and that type parameter is no
longer one of the function's: a function with no other is not generic.
In the same way a parameter with the trait `Hasher` is a hasher, in a file
that imports that name.
:::

:::readable MojoGrimoire.Parse.Place.mentions MojoGrimoire.Parse.Expr.misuses MojoGrimoire.Parse.Expr.listMisuses MojoGrimoire.Parse.Stmt.misuses MojoGrimoire.Parse.Stmt.blockMisuses MojoGrimoire.Parse.outsideWriter MojoGrimoire.Parse.writerMisused
*Rule: what a `Writer` parameter allows.* A `String` has members that
`Writer` does not promise, so a body may use a `Writer` parameter `w` only
to write to it, `w.write(…)`, and to pass it to a `write_to`,
`x.write_to(w)`. Any other use of `w`, such as `w += s`, `len(w)`, a
declaration that hides it or passing it to another function, is outside
the subset.
:::

```pins
MojoGrimoire.Parse.writerMark 1377789069351078894

MojoGrimoire.Parse.someType 4433747697739172550

MojoGrimoire.Parse.writerParams 2783982209729260175

MojoGrimoire.Parse.Place.mentions 2661424043862683426

MojoGrimoire.Parse.Expr.misuses 6248867600763531004

MojoGrimoire.Parse.Expr.listMisuses 18234915874802922355

MojoGrimoire.Parse.Stmt.misuses 17630791851014138062

MojoGrimoire.Parse.Stmt.blockMisuses 17670690543218311087

MojoGrimoire.Parse.outsideWriter 374488450525215030

MojoGrimoire.Parse.writerMisused 4281612649031974609

MojoGrimoire.Parse.hasherTy 2621794881203269419

MojoGrimoire.Parse.someName 1817167378236917004

MojoGrimoire.Parse.someBounds? 11181826372684200456
```
