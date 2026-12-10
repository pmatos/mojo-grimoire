import VersoManual
import MojoGrimoire.Check.KeepPlain
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Plain operands" =>

:::moduleDocs
:::

The plain operands are literals, places of variables, fields and
elements, calls, and unary and binary operations of them. They hold no
transfer, no string, no temporary and no destruction added before or after
them, so a call of them consumes nothing and loads no getter that needs a
cleanup.

:::readable MojoGrimoire.Check.Untouched.plainPlace MojoGrimoire.Check.Untouched.plainExpr MojoGrimoire.Check.Untouched.plainArgs MojoGrimoire.Check.Untouched.plainArgs_iff
A place is plain when it is a variable, a field of a plain place, or an
element of a plain place at a plain index. An expression is plain when it
is an integer or Boolean literal, a plain place, a call with plain
arguments, or a unary or binary operation on plain operands. A list of
arguments is plain when each of them is.
:::

:::readable MojoGrimoire.Check.Untouched.plainPlace_drops MojoGrimoire.Check.Untouched.plainExpr_drops MojoGrimoire.Check.Untouched.plainArgs_drops MojoGrimoire.Check.Untouched.plainExpr_clean MojoGrimoire.Check.Untouched.plainArgs_clean
A plain place, expression or argument list carries no destruction, and a
call of plain arguments loads no getter that needs a cleanup.
:::

:::readable MojoGrimoire.Check.Untouched.plainExpr_noTransfer MojoGrimoire.Check.Untouched.plainExpr_noDrops MojoGrimoire.Check.Untouched.plainArgs_consumed MojoGrimoire.Check.Untouched.plainArgs_literalDrops MojoGrimoire.Check.Untouched.plainExpr_argChecked
A plain expression transfers no place and destroys nothing, plain
arguments consume no place and put no destruction around a literal, and a
plain argument is checked as its expression is.
:::

```pins
MojoGrimoire.Check.Untouched.plainPlace 10132129051932209137

MojoGrimoire.Check.Untouched.plainExpr 11347343459034378533

MojoGrimoire.Check.Untouched.plainArgs 17338330309737240575

MojoGrimoire.Check.Untouched.plainArgs_iff 263723211789892105

MojoGrimoire.Check.Untouched.plainPlace_drops 13107489652050278311

MojoGrimoire.Check.Untouched.plainExpr_drops 7988114268017491427

MojoGrimoire.Check.Untouched.plainArgs_drops 11658978967960935241

MojoGrimoire.Check.Untouched.plainExpr_clean 8514895777582083063

MojoGrimoire.Check.Untouched.plainArgs_clean 16935400225168236850

MojoGrimoire.Check.Untouched.plainExpr_noTransfer 631339420952284226

MojoGrimoire.Check.Untouched.plainExpr_noDrops 10982383018612372773

MojoGrimoire.Check.Untouched.plainArgs_consumed 8841047477250455781

MojoGrimoire.Check.Untouched.plainArgs_literalDrops 15261236892819872967

MojoGrimoire.Check.Untouched.plainExpr_argChecked 4130751158526730879
```
