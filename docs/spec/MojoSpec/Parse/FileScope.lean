import VersoManual
import MojoGrimoire.Parse.FileScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.FileScope` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Errors at file scope: readable blocks" =>

:::moduleDocs
:::

Which syntax error of a file is reported first. Those of the lines at file
scope come before the errors within declarations.

:::readable MojoGrimoire.Parse.bareLine MojoGrimoire.Parse.nameError MojoGrimoire.Parse.partEnd MojoGrimoire.Parse.importLineError MojoGrimoire.Parse.constantError
*Definition: a line that declares.* The name of a `def`, a `struct`, a `trait`
or a constant stands on the line of that word, and is neither `_` nor a
keyword. A constant has a `:`, a `=`, a `,` or a `[` after its name. An
`import`, a `from` and a line of `pass`, `break`, `continue` and `...` end at
the end of their line or at a `;`. They open no block, so a deeper line after
one is an error.
:::

:::readable MojoGrimoire.Parse.refusedKeywords MojoGrimoire.Parse.statementError MojoGrimoire.Parse.fileLineError
*Definition: errors at file scope.* A line is at file scope when it starts a
statement outside every block. These lines are errors there:

: a line that should declare something

  one that breaks the rules above;

: a statement

  an expression, a string literal, `var`, `alias`, `return`, `class`, a
  compound statement, a `comptime if`, `for`, `while` or `assert`, and `async`
  before anything but `def`. When the statement is itself a syntax error, that
  error is the one reported;

: a line after a decorator

  when it is no declaration, and no other decorator.

A declaration starts its line: a `def`, `struct` or `trait` after a `;` is an
error. A line that starts with `fn`, `__extension`, `__enum` or a decorator is
no error at file scope.
:::

:::readable MojoGrimoire.Parse.LineWalk MojoGrimoire.Parse.walkLines MojoGrimoire.Parse.afterModuleDocstring MojoGrimoire.Parse.fileScopeError
*Definition: the first error at file scope.* The lines outside every block, and
the parts of one between `;`, are taken in the order of the file. The first
that is an error gives the error of the file scope. An error at file scope is
reported before every error of a declaration's signature, of a struct's member
or of a body, even one earlier in the file.

A string literal alone on the first line of a file is the docstring of the
file, and one alone on the line after a constant is that of the constant. A
line that starts with `;` is an error, except after such a docstring.
:::

:::readable MojoGrimoire.Parse.memberLineError MojoGrimoire.Parse.checkMembers
*Definition: errors of members.* The members of a type are read in the same way
before any of their types and bodies. A member is a `def` on a line of its own,
a field, a constant, a decorator, or `pass` or `...`. Any other line is an
error, and so is a member whose name is missing or is a keyword. A method may
have a keyword as its name.
:::

:::readable MojoGrimoire.Parse.firstFileError
*Rule: the first error of a file.* A string with no closing quote and an
unexpected character are errors of the file too. The earlier of such an error
and the first error at file scope is reported, the former when both are on one
line. It comes before every other syntax error.
:::

```pins
MojoGrimoire.Parse.bareLine 5251127680549919812

MojoGrimoire.Parse.indentedNext 3027263676565553087

MojoGrimoire.Parse.nameError 15110617977066714030


MojoGrimoire.Parse.fileLineError 17767286902884490779

MojoGrimoire.Parse.fileScopeError 16766693151954011648

MojoGrimoire.Parse.fileScopeError.go 5278932546724883900

MojoGrimoire.Parse.firstFileError 6242480043695171674

MojoGrimoire.Parse.partEnd 6327188558892027327

MojoGrimoire.Parse.importLineError 10726916106689061211

MojoGrimoire.Parse.constantError 1367148414804368476

MojoGrimoire.Parse.refusedKeywords 8113348333365092990

MojoGrimoire.Parse.statementError 6910731711506250190

MojoGrimoire.Parse.LineWalk 16197347835640687993

MojoGrimoire.Parse.walkLines 17516159128976335498

MojoGrimoire.Parse.afterModuleDocstring 16922528605906507242

MojoGrimoire.Parse.memberLineError 18368060521617246577

MojoGrimoire.Parse.checkMembers 16293557130984275122
```
