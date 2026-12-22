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

:::readable MojoGrimoire.Parse.writerMark MojoGrimoire.Parse.hasherTy MojoGrimoire.Parse.someType MojoGrimoire.Parse.writerParams
*Definition: `Writer` and `Hasher` parameters.* A parameter's type may be `Some[K]`, a
value of some type that conforms to the trait `K`. The subset has
`Some[Writer]` and `Some[Hasher]` only: any other trait there is a syntax error. Since
`String` is the only type of the subset that conforms to `Writer`, a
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
MojoGrimoire.Parse.writerMark 9914280805592708842

MojoGrimoire.Parse.someType 18089263273792634004

MojoGrimoire.Parse.writerParams 1285858800678228946

MojoGrimoire.Parse.Place.mentions 15031803300846804126

MojoGrimoire.Parse.Expr.misuses 9903412433205935543

MojoGrimoire.Parse.Expr.listMisuses 8654289497835861001

MojoGrimoire.Parse.Stmt.misuses 15567725623194861443

MojoGrimoire.Parse.Stmt.blockMisuses 9313338529871839097

MojoGrimoire.Parse.outsideWriter 13903572570554178970

MojoGrimoire.Parse.writerMisused 7549643443049071936

MojoGrimoire.Parse.hasherTy 12564179454943608011
```
