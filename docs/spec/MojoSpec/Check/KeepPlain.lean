import VersoManual
import MojoGrimoire.Check.KeepPlain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Plain operands" =>

:::moduleDocs (fingerprint := "4792822672690499910")
:::

The plain operands are literals, places of variables, fields and
elements, calls, and unary and binary operations of them. They hold no
transfer, no string, no temporary and no destruction added before or after
them, so a call of them consumes nothing and loads no getter that needs a
cleanup.

:::readable MojoGrimoire.Check.Untouched.plainPlace MojoGrimoire.Check.Untouched.plainExpr MojoGrimoire.Check.Untouched.plainArgs MojoGrimoire.Check.Untouched.plainArgs_iff (fingerprint := "7898440044400870872")
A place is plain when it is a variable, a field of a plain place, or an
element of a plain place at a plain index. An expression is plain when it
is an integer or Boolean literal, a plain place, a call with plain
arguments, or a unary or binary operation on plain operands. A list of
arguments is plain when each of them is.
:::

:::readable MojoGrimoire.Check.Untouched.plainPlace_drops MojoGrimoire.Check.Untouched.plainExpr_drops MojoGrimoire.Check.Untouched.plainArgs_drops MojoGrimoire.Check.Untouched.plainExpr_clean MojoGrimoire.Check.Untouched.plainArgs_clean (fingerprint := "4097968240807485808")
A plain place, expression or argument list carries no destruction, and a
call of plain arguments loads no getter that needs a cleanup.
:::

:::readable MojoGrimoire.Check.Untouched.plainExpr_noTransfer MojoGrimoire.Check.Untouched.plainExpr_noDrops MojoGrimoire.Check.Untouched.plainArgs_consumed MojoGrimoire.Check.Untouched.plainArgs_literalDrops MojoGrimoire.Check.Untouched.plainExpr_argChecked (fingerprint := "3065132734615183794")
A plain expression transfers no place and destroys nothing, plain
arguments consume no place and put no destruction around a literal, and a
plain argument is checked as its expression is.
:::
