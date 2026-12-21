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

#doc (Manual) "Writer parameters: readable blocks" =>

:::moduleDocs
:::

A function may take a `Writer`, which in the subset is a `String`.

:::readable MojoGrimoire.Parse.writerMark MojoGrimoire.Parse.someType MojoGrimoire.Parse.writerParams
*Definition: `Writer` parameters.* A parameter's type may be `Some[K]`, a
value of some type that conforms to the trait `K`. The subset has
`Some[Writer]` only: any other trait there is a syntax error. Since
`String` is the only type of the subset that conforms to `Writer`, a
parameter of type `Some[Writer]` is a `String` parameter. So is one whose
type is a type parameter bounded by `Writer` alone, as in
`def write_to[W: Writer](self, mut w: W)`, and that type parameter is no
longer one of the function's: a function with no other is not generic.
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


MojoGrimoire.Parse.writerMark 9914280805592708842

MojoGrimoire.Parse.someType 7078566873046816437

MojoGrimoire.Parse.writerParams 11050205654049306320

MojoGrimoire.Parse.Place.mentions 15031803300846804126

MojoGrimoire.Parse.Expr.misuses 2860674741997843984

MojoGrimoire.Parse.Expr.listMisuses 9320623036236077894

MojoGrimoire.Parse.Stmt.misuses 15567725623194861443

MojoGrimoire.Parse.Stmt.blockMisuses 9313338529871839097

MojoGrimoire.Parse.outsideWriter 13903572570554178970

MojoGrimoire.Parse.writerMisused 7549643443049071936
```
