import VersoManual
import MojoGrimoire.Parse.Words
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Words`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Names and keywords: readable blocks" =>

:::moduleDocs
:::

A word is a name or a keyword.

:::readable MojoGrimoire.Parse.loopExits MojoGrimoire.Parse.expressionKeywords MojoGrimoire.Parse.unbindableNames MojoGrimoire.Parse.appliedNames MojoGrimoire.Parse.name MojoGrimoire.Parse.bindingName MojoGrimoire.Parse.word MojoGrimoire.Parse.memberName MojoGrimoire.Parse.fnRemoved MojoGrimoire.Parse.declName MojoGrimoire.Parse.nonDiscardName (pin := MojoGrimoire.Parse.reservedWords) (pin := MojoGrimoire.Parse.keywords) (pin := MojoGrimoire.Core.Name.keywords)
*Definition: names.* A name is an identifier token that is not a keyword:
`def`, `fn`, `struct`, `var`, `ref`, the control-flow words, the boolean
operators and literals, and the words Mojo reserves for other statements
and expressions or keeps for later (`reservedWords`), such as `class`,
`in`, `is`, `match`, `case`, `guard`, `enum`, `union`, `lambda`, `comptime` and
`async`.
`imm`, `mut`, `out` and `deinit` are names except at the start of a
parameter, where they give its convention. There `read` is an error.
Elsewhere `read` is a name, as are `owned` and `alias`. After the
parameter list `raises` marks an effect. It can also name a parameter,
as in `def f(raises: Int) raises`. `break` and `continue`
(`loopExits`) are keywords. So a variable, a parameter, a field, a
function, a struct, a type or an operand named by a keyword is a syntax
error, at the line of the keyword, except where a type or an operand is
read: there `not`, `var`, `ref`, `async`, `await` and `comptime` start an
expression or a pattern of their own, and the error is at the token after
the keyword (`expressionKeywords`). `None` and
`__is_run_in_comptime_interpreter` are values of the prelude, and `None`
is also a type, but no declaration may bind either (`unbindableNames`,
`bindingName`): a variable, a parameter, a field, a function or a struct
of either name is a syntax error. No declaration may have the name `Self` either. `type_of`, `origin_of` and `conforms_to`
stand only before a `(`, and no declaration may bind them either
(`appliedNames`). A method's name in a struct and the
name after `.` may be any identifier, a keyword or one of these two
included (`memberName`). `fn` is no longer part of Mojo: where a
function, a method, a statement or an expression starts, and as the
name of a `var` or `ref` declaration, which then reads as an
expression, `fn` is the syntax error "`fn` has been removed; use `def`
instead" (`fnRemoved`, `declName`). A free function, a struct, a trait, a
field or a parameter cannot be named `_` (`nonDiscardName`).
:::

```pins
MojoGrimoire.Parse.loopExits 504114154156664219

MojoGrimoire.Parse.expressionKeywords 8787286842338912527

MojoGrimoire.Parse.unbindableNames 18313649824866871859

MojoGrimoire.Parse.appliedNames 8199970682311187696

MojoGrimoire.Parse.name 1662757043510684594

MojoGrimoire.Parse.bindingName 1241184213263866093

MojoGrimoire.Parse.word 14161192423671903780

MojoGrimoire.Parse.memberName 738884926086085737

MojoGrimoire.Parse.fnRemoved 11418913149674622628

MojoGrimoire.Parse.declName 14020830145211832369

MojoGrimoire.Parse.nonDiscardName 8562799530281782180

MojoGrimoire.Parse.reservedWords 3170745568566422414

MojoGrimoire.Parse.keywords 13182644082259371033

MojoGrimoire.Core.Name.keywords 16705694696628628281
```
