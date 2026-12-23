import VersoManual
import MojoGrimoire.Parse.Layout
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Layout`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Layout: readable blocks" =>

:::moduleDocs
:::

A statement may take several lines, and a block holds the statements that
stand at one column. This section says, for each line, whether it goes on with
the statement before it or starts a statement, and then in which block. The
result is a sequence of tokens in which `newline` ends a statement, `indent`
starts a block and `dedent` ends one, so that the grammar sees blocks as
brackets.

A line is *deeper* when its column is greater than that of the first line of
the statement.

```
var a = 1 +
2
var b = a
    + 3
```

The first statement goes on at `2`, though that line is no deeper, since an
operand is missing after the `+`. The second one is complete after `a`, so its next line
goes on with it only because it is deeper.

:::readable MojoGrimoire.Parse.wordsBeforeOperand MojoGrimoire.Parse.endsOperand MojoGrimoire.Parse.carriesOn MojoGrimoire.Parse.startsTransferred MojoGrimoire.Parse.joins
*Definition: complete and incomplete.* After an infix operator, or after a word
such as `not`, `if` or `return`, an operand is still to come. An expression can
end in a name, a literal, a closing bracket, `^` or `...`. A token *carries on*
such an expression when it is an infix operator, an opening bracket, a dot, or
one of the words `if`, `and`, `or`, `in`, `is`, `not`, `raises` and `where`.
After a `^`, a name, a literal or a `~` carries on too, since the `^` is then
an exclusive or. A string right after a string, or a t-string right after a
t-string, carries on too: the two are one text.
:::

:::readable MojoGrimoire.Parse.fileWords MojoGrimoire.Parse.Head MojoGrimoire.Parse.headOf
*Definition: kinds of statements.* The first word of a statement, and for
`comptime` the second, give its kind: the header of a function, of a type or
of another block, a constant, an `import`, a `from`, an `assert`, or none of
these. A header is followed by a block after its `:`.
:::

:::readable MojoGrimoire.Parse.Bracket MojoGrimoire.Parse.OpenBlock MojoGrimoire.Parse.Layout
*Definition: the state of the layout.* The layout knows the blocks that are
open, with the column of each and of its header, and the open brackets. A
bracket after an expression that is complete holds the arguments of a call, an
index or a signature. Any other `(` opens a group, and any other `[` a list.

A block can have a *limit*, the column of the innermost `if`, `elif`, `else`,
`try`, `except`, function or type around it. A line that goes on with a
statement in the block stands to the right of the limit, even where an operand
is missing. Neither `while` nor `for` sets a limit.
:::

:::readable MojoGrimoire.Parse.Layout.names MojoGrimoire.Parse.Layout.opensSignature
*Definition: the name of a declaration.* The name after `def`, `struct`,
`enum`, `union`, `trait` or `comptime`, that of a field after `var` and that of
a case after `case` stand on the line of the word before them. The `(` or `[` that opens the signature stands on the line
of the name.
:::

:::readable MojoGrimoire.Parse.Layout.needs MojoGrimoire.Parse.Layout.goesOn
*Rule: a line that goes on.* Outside brackets, a line to the right of the limit
goes on with the statement before it in these cases:

: at any such column

  when the line before ends in an operator, a dot, an arrow, the `:` of a type
  or a word that takes an operand, other than `return` and `raise`; at an
  `else` when a conditional expression or a `guard` waits for it; at the `in` of a `for`; at
  the `:` of a header that is no function and no type; and, in an `assert`, at a
  comma or after one;

: when it is deeper

  after `return`, `raise`, a comma or an assignment, with any token; at a token
  that carries on; and at a string after a string.

A line that starts with `;` goes on with the statement before it when it stands
to the right of the limit of the block. Nothing goes on after a docstring or a
`;`, nor with an `import` or a `from`, nor, by its column alone, with a
statement on the line of a header.
:::

:::readable MojoGrimoire.Parse.Layout.goesOnInGroup
*Rule: a line break in brackets.* In the brackets of a call, an index, a
signature or `{}`, any line goes on. This includes the lines in a group or a
list within them. In the brackets of a group or a list alone, a deeper line
goes on. Any other line may give what is still needed there: an operand, a
comma, an `else`, a `for` or the closing bracket. It may not carry on an
expression that is complete, nor give an element after a comma. So

```
var a = (1
+ 2)
```

is a syntax error.
:::

:::readable MojoGrimoire.Parse.Layout.misplacedName MojoGrimoire.Parse.Layout.breakLine
*Definition: the line of the error.* When a line does not go on and the
statement before it is not complete, the program has a syntax error. It is on
the new line when that line starts with something that may not start a line,
such as the name of a declaration, and at the end of the line before when
something is missing there. After `struct`, `trait` and the `var` of a field, a
keyword on the next line is no misplaced name: the name is missing.
:::

:::readable MojoGrimoire.Parse.docstringLine MojoGrimoire.Parse.closeBlocks MojoGrimoire.Parse.Layout.newLine
*Rule: blocks.* A line that starts a statement right after a header opens the
block of the header when it is deeper, and its column becomes that of the
block. When a function or a type starts with a docstring on a line of its own,
the line after the docstring sets the column instead.

Any other statement belongs to the block with its column. Every block with a
greater column ends before it. A column that belongs to no open block is a
syntax error on that line. The docstring of a field, a case or a constant may stand
at another column of the same block.
:::

:::readable MojoGrimoire.Parse.Layout.step
*Definition: reading a token.* The first token of a statement sets its kind and
its limit. A `:` outside brackets ends a header, and the statements that follow
on its line form the whole block. A `;` outside brackets starts another
statement on the line. Within the brackets of a comprehension, any line goes on
from its first `for`.
:::

:::readable MojoGrimoire.Parse.Layout.close MojoGrimoire.Parse.layoutLines MojoGrimoire.Parse.layout
*Definition: the layout of a file.* The first line of the file, or the one
after its docstring, sets the column of file scope. The rules above decide each
later line in turn. In the brackets of a `from`, a comma, an `as` and the name
after an `as` never start a line. When a docstring stands on the line of a
header and a deeper line follows, both belong to the block. At the end of the
file every open block ends.
:::

:::readable MojoGrimoire.Parse.lexAll MojoGrimoire.Parse.lex
*Definition: the tokens of a file.* The tokens of a file are the layout of its
lines. An error in the characters is kept with them, and a file that has none
is the sequence of its tokens.
:::

```pins

MojoGrimoire.Parse.wordsBeforeOperand 3863139061048694839

MojoGrimoire.Parse.endsOperand 3348282700599927586

MojoGrimoire.Parse.carriesOn 10746688178485293484

MojoGrimoire.Parse.startsTransferred 774685918079122506

MojoGrimoire.Parse.fileWords 5325373545760558547

MojoGrimoire.Parse.Head 10034890814376057558

MojoGrimoire.Parse.headOf 18361374924088982015

MojoGrimoire.Parse.Bracket 17301108245425959616

MojoGrimoire.Parse.OpenBlock 9609113542345418393

MojoGrimoire.Parse.Layout 3880564593295791258

MojoGrimoire.Parse.Layout.names 3017298721977741543

MojoGrimoire.Parse.Layout.opensSignature 2171511210049586809

MojoGrimoire.Parse.Layout.needs 4839941292920532069

MojoGrimoire.Parse.Layout.goesOn 9522346792391493784

MojoGrimoire.Parse.Layout.goesOnInGroup 15089466842149060909

MojoGrimoire.Parse.Layout.misplacedName 334934894597836619

MojoGrimoire.Parse.Layout.breakLine 13215867447493901839

MojoGrimoire.Parse.docstringLine 6710740923276931703

MojoGrimoire.Parse.closeBlocks 5085196706209022852

MojoGrimoire.Parse.Layout.newLine 686773425266952559

MojoGrimoire.Parse.Layout.step 16447853014791891694

MojoGrimoire.Parse.Layout.close 15524577071971141406

MojoGrimoire.Parse.layoutLines 1574522906834745032

MojoGrimoire.Parse.layout 18164303547620604763

MojoGrimoire.Parse.lexAll 10957067248036163745

MojoGrimoire.Parse.lex 7842317872575579965

MojoGrimoire.Parse.joins 11457905936018361605
```
