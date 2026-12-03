import VersoManual
import MojoGrimoire.Soundness.Statement
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checker soundness" =>

:::moduleDocs (fingerprint := "3763761728434306333")
:::

The statement of checker soundness. A fragment specifies the source syntax
covered by a proof. Acceptance is the result of the executable checker,
and evaluation starts from the output of the executable elaborator.

:::readable MojoGrimoire.Soundness.Allowed MojoGrimoire.Soundness.SoundOn (fingerprint := "6331403124429071487")
For each source program in the fragment that the checker accepts, run its elaboration at the default depth. At every amount of fuel it must finish, exhaust fuel or depth, or stop at an out-of-bounds index. An ownership or type error is excluded.
:::

:::readable MojoGrimoire.Soundness.run_of_accepted MojoGrimoire.Soundness.SoundOn.run (fingerprint := "3949507236629755500")
On an accepted program the checked driver and direct execution of the elaboration give exactly the same outcome, including printed output. Soundness therefore applies to the driver.
:::

:::readable MojoGrimoire.Soundness.scalarExpr MojoGrimoire.Soundness.scalarStmt MojoGrimoire.Soundness.scalarBlock MojoGrimoire.Soundness.ScalarMain (fingerprint := "6853443276216469114")
The scalar fragment has a single parameterless `main` returning `None`. Its expressions are integer and Boolean literals, variables, and unary and binary operators. Its statements are `pass`, scalar declarations (with or without an initializer), assignment to a variable, `print`, `if` and `while`. The grammar allows arbitrary nesting and places no bound on iteration. The checker supplies the typing and initialization conditions.
:::

:::readable MojoGrimoire.Soundness.soundEmptyMain (fingerprint := "1440040450761337491")
The elaborated empty main has a permitted outcome for every fuel setting, including settings too small to finish the call or its cleanup.
:::
