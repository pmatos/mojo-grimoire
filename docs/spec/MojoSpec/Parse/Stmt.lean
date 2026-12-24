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
docstring, and one alone on the line after a field or a case belongs to it; every
other string literal in a struct's body is a syntax error.

:::readable MojoGrimoire.Parse.traitComposition MojoGrimoire.Parse.conformances MojoGrimoire.Parse.PState.deinitScope MojoGrimoire.Parse.memberEnd MojoGrimoire.Parse.memberDocstring MojoGrimoire.Parse.simpleMember MojoGrimoire.Parse.lineMembers MojoGrimoire.Parse.members MojoGrimoire.Parse.addDecorators MojoGrimoire.Parse.structDecl (pin := MojoGrimoire.Parse.emptyBody) (pin := MojoGrimoire.Parse.fileScopeError) (pin := MojoGrimoire.Parse.docstringOnly)
*Definition: structs.*

$$`\begin{array}{lcl}
\mathit{struct} & ::= & \mathit{decorator}^*~\mathsf{struct}~S~\mathit{tparams}^?~(\mathit{traits})^?~(\mathsf{where}~e)^?~\mathit{body} \\
\mathit{traits} & ::= & (\,) \mid (\mathit{conformance}~(,~\mathit{conformance})^*~,^?) \\
\mathit{conformance} & ::= & \mathsf{not}^?~\mathit{composition}~(\mathsf{where}~e~(\mathsf{else}~e)^?)^? \\
\mathit{composition} & ::= & \mathit{trait}~(\mathbin{\&}~\mathit{trait})^* \\
\mathit{trait} & ::= & \mathit{name} \mid \mathit{ftype} \mid (\mathit{composition}) \\
\mathit{body} & ::= & :~\mathit{fields} \mid :~\mathsf{newline}~\mathsf{indent}~(\mathit{string}~\mathsf{newline})^?~\mathit{member}^+~\mathsf{dedent} \\
\mathit{member} & ::= & \mathit{fields} \mid \mathit{const}~\mathsf{newline} \mid \mathit{decorator}^*~\mathit{fun} \\
\mathit{fields} & ::= & \mathit{field}~(;~\mathit{field})^*~;^?~\mathsf{newline} \\
\mathit{field} & ::= & \mathsf{var}~x:\mathit{type}~(\mathsf{newline}~\mathit{string})^? \mid \mathsf{pass} \mid \mathsf{...} \mid \mathsf{case}~c~((\mathit{type}^*))^?~(\mathsf{newline}~\mathit{string})^?
\end{array}`

The type of a field can itself be a function type. Its parameter
names are in scope in later parameter types and in its result,
including in subscripts. An `enum` or a `union` is written as a struct is,
with its keyword, and only it has cases. Neither a struct nor a field may be named
`_`, `None` or
`__is_run_in_comptime_interpreter` (`nonDiscardName`). A struct's
conformances are recorded in the order written. They say how
its values are copied: `ImplicitlyCopyable` implicitly, and so `TrivialRegisterPassable`, which implies it;
`Copyable` explicitly; and otherwise not at all. `TrivialRegisterPassable`
also makes the struct pass by value. Other prelude traits, such as
`Movable`, leave these properties unchanged. An unknown trait name
fails resolution. Empty parentheses after
the name declare no conformances. Each entry in the comma list may join
names with `&`, and the list may end with a comma. `K & L where c` gives both
traits the condition `c`, and `not K` stands for `K where False`; the signature
of the struct records them apart from the other traits. For example,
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
of the `:` is also the whole body unless the next line is deeper. The members
that are none, or have no name, are syntax errors before all others of the
declaration (`checkMembers`). A string
literal alone on the line after a field or a case, when no
`;` ends that member, is its docstring, and a `;` that starts the
line after it continues the member's line (`memberDocstring`). Every other
string literal in a body, alone on its line or not, is a syntax error,
"bare expressions must not appear within structs". A field whose type names
the places that a pointer may point to is outside the subset.
:::

:::readable MojoGrimoire.Parse.traitMembers MojoGrimoire.Parse.traitDecl MojoGrimoire.Parse.takeMemberGenerics MojoGrimoire.Parse.addStruct MojoGrimoire.Parse.addFun MojoGrimoire.Parse.declaration MojoGrimoire.Parse.decls MojoGrimoire.Parse.parseTokens MojoGrimoire.Parse.parseLines MojoGrimoire.Parse.parseRaw
*Definition: programs.* An error in the text of the file or at file scope
is reported before any other syntax error of the program
(`firstFileError`). The others are reported in the order of the file. A program is a
sequence of structs, types with cases, traits, functions and constants,
in any order, with imports among them (`importLine`), after the docstring of
the file if it has one. A line of `pass`, `break`, `continue` or `...` alone
between them is skipped. The program's
order of declarations records them, each
struct with the order of its members. Any declaration but an
import may have decorators before it (`decorators`). A `pass` or a `...` may stand among them and
declares nothing. A function declared with `fn` is a syntax error
(`fnRemoved`), after a decorator too. `parseTokens` also gives every function, method,
initializer and destructor in the order of the file, with the lines of its
statements, and each declaration, a replaced `__init__` or `__deinit__`
included, with its struct, the line of its `def` and whether it declares
`raises`. The identities of calls that supply places start afresh
in each function body.
The builtin type names
that the program's structs take are bound to them as it is read
(`bindBuiltinNames`). A generic function's type parameters are recorded
with it (`addFun`), those of a later function of its name apart from those of
the first, and a
generic method's with its struct, as `S.m` (`addStruct`), unless a method
of its name comes first. The default values of parameters and the decorators
are recorded with the program once its last declaration is read (`decls`), and
so are the questions about the build that it imports (`withBuildImports`).

$$`\mathit{trait} ::= \mathsf{trait}~K~(\mathit{traits})^?~:~\mathsf{newline}~\mathsf{indent}~(\mathit{string}~\mathsf{newline})^?~\mathit{member}^+~\mathsf{dedent}`

A trait is read as a struct marked as a trait (`traitDecl`): the traits in
its parentheses are the ones it refines, without conditions. Its body may be
`pass` on the line of the `:`. Otherwise the body, which may start with
a docstring, holds methods, compile-time constants, `pass`, `...` and fields, read as a struct's
(`traitMembers`). In each method `self` has the trait's type, and a method
whose body holds `...` is a requirement; the others are default bodies.
:::

```pins
MojoGrimoire.Parse.traitComposition 8742463182203813731

MojoGrimoire.Parse.conformances 5043660829022961691

MojoGrimoire.Parse.PState.deinitScope 3358394852613628601

MojoGrimoire.Parse.memberEnd 14135602671412604530

MojoGrimoire.Parse.members 4367553790453592543

MojoGrimoire.Parse.structDecl 10759904823788987788

MojoGrimoire.Parse.emptyBody 8647727197620823249

MojoGrimoire.Parse.fileScopeError 16766693151954011648

MojoGrimoire.Parse.docstringOnly 15762128179189233087

MojoGrimoire.Parse.addStruct 17789646104589206210

MojoGrimoire.Parse.addFun 12292532358679489644

MojoGrimoire.Parse.decls 16692900632285877164

MojoGrimoire.Parse.parseLines 10106175752027009632

MojoGrimoire.Parse.parseTokens 10455993797254162089

MojoGrimoire.Parse.parseRaw 4844021390991998508

MojoGrimoire.Parse.simpleMember 7297442770444577542

MojoGrimoire.Parse.lineMembers 12774654031615810044

MojoGrimoire.Parse.traitMembers 12918240146424708840

MojoGrimoire.Parse.traitDecl 18336371821959157730

MojoGrimoire.Parse.takeMemberGenerics 8852234810441064164

MojoGrimoire.Parse.addDecorators 1798540361119791506

MojoGrimoire.Parse.declaration 14088671183354755420

MojoGrimoire.Parse.memberDocstring 5489863560108077644
```
