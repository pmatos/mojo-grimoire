import VersoManual
import MojoGrimoire.Parse.PatternSyntax
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of patterns" =>

:::moduleDocs
:::

```
pattern  ::= alt { "as" name } { "," alt { "as" name } } [ "," ]
alt      ::= part [ "|" alt ]
part     ::= ( "var" | "ref" ) part
           | "_" | name | literal | "==" operand
           | member
           | [ type ] "." name [ "(" args ")" ]
           | type "(" args ")"
           | "(" [ pattern ] ")"
           | "[" args "]"
args     ::= [ arg { "," arg } [ "," ] ]
arg      ::= name "=" pattern | "*" ( name | "_" ) | pattern
```

:::readable MojoGrimoire.Parse.endsPattern MojoGrimoire.Parse.namedPattern MojoGrimoire.Parse.patternType MojoGrimoire.Parse.caseOfType?
*Definition: names in patterns.* A name in a pattern always binds a part, also
when a variable, a function or a type has that name. `_` matches any value
and binds nothing. A name with a dot, such as `E.a`, `c.x` or `m.E.a`, is the
value of that member.
:::

:::readable MojoGrimoire.Parse.patternAs MojoGrimoire.Parse.asNames MojoGrimoire.Parse.patternsAfter MojoGrimoire.Parse.patternOr MojoGrimoire.Parse.patternArgs MojoGrimoire.Parse.patternCase MojoGrimoire.Parse.patternPart MojoGrimoire.Parse.patternValue MojoGrimoire.Parse.exprAfter
*Rule: how patterns nest.* A comma binds loosest, then `as`, then `|`: in
`1 | 2 as n, m` the pattern is a pair, and `n` names its first part. A comma
outside parentheses makes a tuple only in a `case`. `var` and `ref` hold for
every name in the part that follows them, also inside parentheses. After `==`
stands one operand, so `== a + b` is no pattern and `== (a + b)` is one. What
is an expression but no pattern, such as `1 + 2`, is an `invalidPattern`, and
what is neither is a `syntaxError`. The rest of a list, `*m`, takes no `as`.
:::

:::readable MojoGrimoire.Parse.NameNumbers MojoGrimoire.Parse.numberNames MojoGrimoire.Parse.numberAll MojoGrimoire.Parse.pattern
*Definition: the names of a pattern.* The names are numbered from left to
right. The alternatives of `|` bind the same names, so a name of a later
alternative is the one of the first.
:::

```pins

MojoGrimoire.Parse.endsPattern 5225329388461610877

MojoGrimoire.Parse.namedPattern 17296329994098262378

MojoGrimoire.Parse.patternType 1675239158279677250

MojoGrimoire.Parse.patternAs 7261599218367078105

MojoGrimoire.Parse.asNames 9516161863403751293

MojoGrimoire.Parse.patternsAfter 13431223093233724008

MojoGrimoire.Parse.patternOr 16367702534863230819

MojoGrimoire.Parse.patternArgs 14418318106860759772

MojoGrimoire.Parse.patternCase 11724989239674137240

MojoGrimoire.Parse.patternPart 17448425433655303070

MojoGrimoire.Parse.patternValue 10654417078895591710

MojoGrimoire.Parse.exprAfter 17614380460773148025

MojoGrimoire.Parse.NameNumbers 11540331298040768324

MojoGrimoire.Parse.numberNames 222731560705719185

MojoGrimoire.Parse.numberAll 17897211896399288525

MojoGrimoire.Parse.pattern 9857650639562153477

MojoGrimoire.Parse.caseOfType? 14931212685313136424
```
