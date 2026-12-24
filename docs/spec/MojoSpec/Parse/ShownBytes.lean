import VersoManual
import MojoGrimoire.Parse.ShownBytes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Changes of bytes that a text shows" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Expr.someHolds MojoGrimoire.Parse.Stmt.someHolds MojoGrimoire.Parse.holdsBytes MojoGrimoire.Parse.TyEnv.bytesPlace MojoGrimoire.Parse.TyEnv.bytePlace MojoGrimoire.Parse.TyEnv.givesByte MojoGrimoire.Parse.Stmt.changesBytes MojoGrimoire.Parse.Stmt.anyChangesBytes
*Definition: a change of a byte.* A statement changes a byte of a list, an array or a pointer
when it assigns to one, binds a `ref` to one, passes one to a call that may change it, or
loops over them with `for ref`.
:::

:::readable MojoGrimoire.Parse.TyEnv.keepsBytes MojoGrimoire.Parse.outsideShownBytes MojoGrimoire.Parse.TyEnv.changedText
*Excluded programs.* `StringSpan(unsafe_from_utf8=b)` shows the bytes $`b` where they are, so an
assignment `b[0] = 65` changes the text that it shows. A block that keeps such a text in a
variable and later changes one of its bytes is outside the subset. A change of the list as a
whole, such as `b.append(65)`, is not: it makes the text invalid.
:::

:::readable MojoGrimoire.Parse.TyEnv.usesShown MojoGrimoire.Parse.TyEnv.keepsViews
*Excluded list literals.* `[s.strip(), t.strip()]` is an array of views. A block that keeps
one in a variable, or loops over one, and later uses `s` or `t` is outside the subset.
:::

```pins

MojoGrimoire.Parse.Expr.someHolds 6239196135000423779

MojoGrimoire.Parse.Stmt.someHolds 1463311820187112986

MojoGrimoire.Parse.holdsBytes 3852451706127953674

MojoGrimoire.Parse.TyEnv.bytesPlace 6006952699330700099

MojoGrimoire.Parse.TyEnv.bytePlace 15401214479020998820

MojoGrimoire.Parse.TyEnv.givesByte 4388253827429013293

MojoGrimoire.Parse.Stmt.changesBytes 5354127498344499561

MojoGrimoire.Parse.Stmt.anyChangesBytes 2059144033781509742

MojoGrimoire.Parse.TyEnv.keepsBytes 13082351380812839711

MojoGrimoire.Parse.outsideShownBytes 5418558044469588777

MojoGrimoire.Parse.TyEnv.changedText 6175841784177474957

MojoGrimoire.Parse.TyEnv.usesShown 14294648610396486531

MojoGrimoire.Parse.TyEnv.keepsViews 955168848472583542
```
