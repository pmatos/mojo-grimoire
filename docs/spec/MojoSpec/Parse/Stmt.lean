import VersoManual
import MojoGrimoire.Parse.Stmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Stmt`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Functions, structs and programs: readable blocks" =>

:::moduleDocs
:::

The syntax of functions, structs and programs, whose bodies are blocks.

Each function is recorded with the lines where its statements start, and
with its struct and the line of its `def`, for the check of the
constructs outside the subset (`MojoGrimoire.Parse.Subset`). A function
or a method declared with `fn`, which is no longer part of Mojo, is a
syntax error. A parameter, a free function, a struct or a field named
`_` is also a syntax error. A method may have that name.

An ordinary method's receiver may omit its type, which is the
enclosing struct. A struct's conformances are recorded in the order written,
and say how it is copied: `ImplicitlyCopyable` implicitly, as
`TrivialRegisterPassable`, which implies it; `Copyable` explicitly; and
otherwise not at all. A struct's body may stand on the line of its `:`. A
string literal alone on the first line of a struct's body is the struct's
docstring, and one alone on the line after a field is the field's; every
other string literal in a struct's body is a syntax error.

:::readable MojoGrimoire.Parse.conv MojoGrimoire.Parse.params MojoGrimoire.Parse.originNames MojoGrimoire.Parse.bounds MojoGrimoire.Parse.typeParams MojoGrimoire.Parse.funDecl
*Definition: functions.*

$$`\begin{array}{lcl}
\mathit{fun} & ::= & \mathsf{def}~f~([\mathit{tparam}^+])^?(\mathit{param}^*)~\mathsf{raises}^?~(\to \mathit{result})^?~\mathit{block} \\
\mathit{tparam} & ::= & T~(:~K~(\&~K)^*)^? \\
\mathit{param} & ::= & \mathit{conv}^?~x~(:\mathit{type})^? \\
\mathit{conv} & ::= & \mathsf{imm} \mid \mathsf{mut} \mid \mathsf{var} \mid \mathsf{ref} \mid \mathsf{out} \mid \mathsf{deinit} \\
\mathit{result} & ::= & \mathit{type} \mid \mathsf{ref}~[x^+]~\mathit{type}
\end{array}`

`imm` is $`\mathsf{read}`, as is a parameter without a convention, and
`var` is $`\mathsf{owned}`. At the start of a parameter `read` is a
syntax error, and `imm`, `mut`, `out` and `deinit` each require a name
after them. Thus `mut: Int` lacks a name and `mut mut: Int` names a
mutable parameter `mut`. A parameter cannot be named `_`. The name
`owned` in `owned xs: T` lacks a type. A method's first input may omit its
type even when a result comes first. The same holds for `out self` in
an initializer. Omitting the type of a later method input gives
`invalidType`, even when that input is named `self`. A function
without a result returns $`\mathsf{None}`. `raises` is part of the
function type. A call that may raise requires a surrounding handler or a
function that declares `raises`. A result `ref [a, b] T` is a reference with the origins of the
parameters named; it names at least one. In either kind of result,
`lambda:` starts a lambda expression, outside the subset. The syntax
error falls at the first token of its body or, if absent, at the end
of the file. A method's name may be a
keyword, `_`, `None` or `__is_run_in_comptime_interpreter` (`memberName`).
A free function or a parameter may have none of these names
(`nonDiscardName`). Each parameter is in scope in the types of later
parameters, the result and the body. For example, in
`def f(List: Int, x: List[1])` the first parameter hides `List`
in the type of the second, so the brackets denote a subscript.
A function or a method may take type parameters, each a name with the
traits that bound it (`typeParams`, `bounds`), which make it generic; the
program records them with the function, or with the method's struct.
Each function is recorded with the lines where the statements of its
body start, the struct it belongs to, the line of its `def` and whether it declares
`raises`, for overload resolution and the permission to propagate errors.
:::

:::readable MojoGrimoire.Parse.traitComposition MojoGrimoire.Parse.conformances MojoGrimoire.Parse.PState.deinitScope MojoGrimoire.Parse.memberEnd MojoGrimoire.Parse.simpleMember MojoGrimoire.Parse.lineMembers MojoGrimoire.Parse.members MojoGrimoire.Parse.structDecl (pin := MojoGrimoire.Parse.emptyBody) (pin := MojoGrimoire.Parse.fileScopeError) (pin := MojoGrimoire.Parse.docstringOnly)
*Definition: structs.*

$$`\begin{array}{lcl}
\mathit{struct} & ::= & (@\mathsf{fieldwise\_init})^?~\mathsf{struct}~S~(\mathit{traits})^?~\mathit{body} \\
\mathit{traits} & ::= & (\,) \mid (\mathit{composition}~(,~\mathit{composition})^*~,^?) \\
\mathit{composition} & ::= & \mathit{trait}~(\mathbin{\&}~\mathit{trait})^* \\
\mathit{trait} & ::= & \mathit{name} \mid (\mathit{composition}) \\
\mathit{body} & ::= & :~\mathit{fields} \mid :~\mathsf{newline}~\mathsf{indent}~(\mathit{string}~\mathsf{newline})^?~\mathit{member}^+~\mathsf{dedent} \\
\mathit{member} & ::= & \mathit{fields} \mid \mathit{fun} \\
\mathit{fields} & ::= & \mathit{field}~(;~\mathit{field})^*~;^?~\mathsf{newline} \\
\mathit{field} & ::= & \mathsf{var}~x:\mathit{type}~(\mathsf{newline}~\mathit{string})^? \mid \mathsf{pass}
\end{array}`

The type of a field can itself be a function type. Its parameter
names are in scope in later parameter types and in its result,
including in subscripts. Neither a struct nor a field may be named
`_`, `None` or
`__is_run_in_comptime_interpreter` (`nonDiscardName`). A struct's
conformances are recorded in the order written. They say how
its values are copied: `ImplicitlyCopyable` implicitly, and so `TrivialRegisterPassable`, which implies it;
`Copyable` explicitly; and otherwise not at all. `TrivialRegisterPassable`
also makes the struct pass by value. Other prelude traits, such as
`Movable`, leave these properties unchanged. An unknown trait name
fails resolution. Empty parentheses after
the name declare no conformances. Each entry in the comma list may join
names with `&`, and the list may end with a comma. For example,
`S((Movable & Copyable),)` declares the same traits in the same order as
`S(Movable, Copyable)`. The method `__init__` is the
initializer, the last one declared, with the ones before it kept apart,
and the bodies of `__deinit__` and of `__del__`, the destructor's older
name, are the destructor's; every other function is a method. The
destructor's declarations are recorded in source order, and the last
one's body is the destructor's. The destructor is recorded with `self`
alone as its parameter (`deinitScope`), the scope in which validation
checks it.
The syntax also gives the order of the members in the source: each field
and each method where it stands, and a second `__init__`, or the last of
a struct's destructors, where it stands; a second destructor is a
redefinition. A member declared with `fn`
is a syntax error (`fnRemoved`). Fields and `pass` share a line when `;`
separates them, and a `;` may end it (`memberEnd`); a method after a `;`
is a syntax error, "'def' statement must be on its own line", and so are
a string literal and any other expression on such a line. A body may
stand on the line of the struct's `:`, as fields and `pass` alone
(`lineMembers`). A string literal alone on the first line of a body on
lines of its own is the struct's docstring, which is no member: a body
that holds nothing else is a syntax error, "body must not be empty"
(`emptyBody`), unless the file ends after it (`docstringOnly`); an error
at file scope is reported before it (`fileScopeError`). A docstring alone on the line
of the `:` is also the whole body unless the next line is deeper or
starts with `;`, which then stands where a member starts. A string
literal alone on the line after a field, when no
`;` ends the field, is the field's docstring, and a `;` that starts the
line after it continues the field's line (`simpleMember`). Every other
string literal in a body, alone on its line or not, is a syntax error,
"bare expressions must not appear within structs". A `;` that starts a
line among the members continues the line before when it stands right of
the `struct`, and in a method's body when it stands right of the `def`.
:::

:::readable MojoGrimoire.Parse.traitMembers MojoGrimoire.Parse.traitDecl MojoGrimoire.Parse.takeMemberGenerics MojoGrimoire.Parse.addStruct MojoGrimoire.Parse.addFun MojoGrimoire.Parse.decls MojoGrimoire.Parse.parseLines MojoGrimoire.Parse.parseRaw
*Definition: programs.* An error in the text of the file or at file scope
is reported before any other syntax error of the program
(`firstFileError`). Of the others, a dedent to no enclosing indentation and
the first error of a declaration are reported in the order of the file, the
former when both are on one line. A program is a
sequence of structs, traits and functions,
in any order, which the program's order of declarations records, each
struct with the order of its members. The only decorator is
`@fieldwise_init`. A function declared with `fn` is a syntax error
(`fnRemoved`), after the decorator too. `parseLines` also gives every function, method,
initializer and destructor in the order of the file, with the lines of its
statements, and each declaration, a replaced `__init__` or `__deinit__`
included, with its struct, the line of its `def` and whether it declares
`raises`. The identities of calls that supply places start afresh
in each function body.
The builtin type names
that the program's structs take are bound to them as it is read
(`bindBuiltinNames`). A generic function's type parameters are recorded
with it (`addFun`), unless a function of its name comes first, and a
generic method's with its struct, as `S.m` (`addStruct`), unless a method
of its name comes first.

$$`\mathit{trait} ::= \mathsf{trait}~K~(\mathit{traits})^?~:~\mathsf{newline}~\mathsf{indent}~(\mathit{string}~\mathsf{newline})^?~(\mathit{fields} \mid \mathit{fun})^+~\mathsf{dedent}`

A trait is read as a struct marked as a trait (`traitDecl`): the traits in
its parentheses are the ones it refines, and its body, which may start with
a docstring, holds methods, `pass` and fields, read as a struct's
(`traitMembers`). In each method `self` has the trait's type, and a method
whose body holds `...` is a requirement; the others are default bodies.
:::

```pins
MojoGrimoire.Parse.conv 18215956341364636920

MojoGrimoire.Parse.params 4030164708549426755

MojoGrimoire.Parse.originNames 17112415663723282953

MojoGrimoire.Parse.funDecl 4903267417514245046

MojoGrimoire.Parse.traitComposition 12061812208696435524

MojoGrimoire.Parse.conformances 8592667026029636792

MojoGrimoire.Parse.PState.deinitScope 14010271947414534010

MojoGrimoire.Parse.memberEnd 9651604206980622779

MojoGrimoire.Parse.members 15298917060597818959

MojoGrimoire.Parse.structDecl 13745624735413993426

MojoGrimoire.Parse.emptyBody 14400839984932252793

MojoGrimoire.Parse.fileScopeError 8618853639772654148

MojoGrimoire.Parse.docstringOnly 8402210401873505012

MojoGrimoire.Parse.addStruct 11388913567352384523

MojoGrimoire.Parse.addFun 5454893794037175878

MojoGrimoire.Parse.decls 5054606769877432194

MojoGrimoire.Parse.parseLines 665164312431108094

MojoGrimoire.Parse.parseRaw 10897762275554237166

MojoGrimoire.Parse.simpleMember 12369941177111230497

MojoGrimoire.Parse.lineMembers 9646865178051628953

MojoGrimoire.Parse.traitMembers 17073482267723952178

MojoGrimoire.Parse.traitDecl 18224019530378590982

MojoGrimoire.Parse.bounds 8568786737113364919

MojoGrimoire.Parse.typeParams 18372649594283099984

MojoGrimoire.Parse.takeMemberGenerics 17708919763206274739
```
