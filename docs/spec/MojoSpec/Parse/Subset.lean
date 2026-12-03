import VersoManual
import MojoGrimoire.Parse.Subset
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Subset`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Constructs outside the subset: readable blocks" =>

:::moduleDocs (fingerprint := "12763515758661642542")
:::

The constructs outside the subset that the model covers (#180).

A program outside the subset ends with exit 3, never with a checker error
class: a class claims that Mojo rejects the program, and the compiler may
accept it. The human ruled this on 2026-11-20. Every exclusion is
temporary, since the goal is a model of the whole of Mojo, and only the
human adds a construct to the list on `docs/decisions/semantics-parser.md`.
Five constructs are on it today, each a ruling or a decision page puts
outside the subset:

- a string literal anywhere but as an argument of the `print` statement,
  also written `_ = print(…)` (#250): the Phase 1 subset has no string
  type, and `print` alone takes string literals;
- a call of the standard library's `range` anywhere but as the one
  argument of `List[T](…)`, by the ruling of 2026-11-19 on #121;
- the statements `break` and `continue`, wherever they stand, by the
  ruling of 2026-11-22 on #268, until #276 supports them after #96's flow
  parts. The parser reads each as a call of a callee of its name
  (`loopExits`), which no function or struct of a program has, since both
  are keywords;
- a function of the program used as a value, any use of its name but a
  call of it, by the ruling of 2026-11-30 on #197 (#409);
- two functions, or two methods of one struct, of one name that the
  compiler takes as overloads, by the same ruling (#408).

The compiler takes two declarations of one name as overloads unless their
parameters, but `out` ones, match in order, in type and in the kind of
their convention: `imm` and `mut` are one kind, `var` and `deinit` one
other, and `ref` a third. Names and results are not compared: a match is
"redefinition of function … with identical signature", or "cannot
overload on return type" or "on argument conventions", which keeps the
checker's error. An `__init__` that repeats the synthesized initializer
of a `@fieldwise_init` struct is rejected too, with "'S' has an explicitly
declared fieldwise initializer", and keeps the checker's `duplicate`, by
a rule of its own (`MojoGrimoire.Check.repeatsFieldwise`, #449). An
`__init__` that is an overload of the synthesized one is not excluded yet:
the parser keeps the last `__init__` alone, in place of the synthesized
one (#417). Where an `out` parameter is involved, the compiler
accepts some matches, by rules not yet settled (#417), and they keep the
checker's error too. A free `main` takes no overloads, nor a destructor, a
name that is also a struct's, a field's of the method's struct, or a
method of a struct declared twice, which the compiler rejects; nor do
declarations of which one the compiler rejects alone: a parameter name
repeated, a type that is not one of the program, such as `Self` outside a
struct, `List[None]` or a function, two `out` parameters or one with a
result, a `deinit` one but on a method's parameter of its struct's type, an
`out self` but on `__init__`, a method whose first parameter is not its
`self`, an `__init__` without `out self`, an origin that names no
parameter passed as a location, or an operator method of the wrong number
of operands.

Telling whether `print` and `range` are the standard library's needs the
names in scope: a variable, a parameter, a struct or a function named
`print` makes the `print` statement a call of it, whose string arguments
are outside the subset (#176, #244), and one named `range` hides the
standard library's `range` (#176). A destructor's body has `self` alone in
scope, as in the checker. It needs no types, so this check runs on
the program as parsed, before inference, which rewrites `p += e` and a
`print` statement that is a call into other forms. Docstrings are skipped by
the parser and are not string literals of the program.

The program is outside the subset wherever the construct stands, whatever
other error it has: the check reports the first construct in the order of
the file, at the line where the statement that holds it starts, or for an
overload at the line of the `def` that repeats the name, and the driver
prints `outside the subset: line N: MESSAGE` and exits with 3.

:::readable MojoGrimoire.Parse.Outside MojoGrimoire.Parse.ReadError MojoGrimoire.Parse.outsideString MojoGrimoire.Parse.outsideRange MojoGrimoire.Parse.outsideLoopExit MojoGrimoire.Parse.outsideFunValue MojoGrimoire.Parse.outsideOverload MojoGrimoire.Parse.loopExit (pin := MojoGrimoire.Parse.loopExits) (fingerprint := "2347850662853489825")
*Definition: constructs outside the subset.* A construct outside the
subset is reported with the line where the statement that holds it starts
and what it is: a string literal outside `print`, a call of `range`
outside $`\mathsf{List}[T](\ldots)`, a $`\mathsf{break}` or
$`\mathsf{continue}` statement (#268), which the parser reads as a call
with no arguments of a callee of that name (`loopExit`), a function of
the program used as a value (#409), or an overloaded function or method
(#408), the last two by the ruling of 2026-11-30 on #197. The text of a
file is no program of the subset when it has a syntax error or such a
construct.
:::

:::readable MojoGrimoire.Parse.funValue (fingerprint := "8318866092176132597")
*Definition: a function as a value.* A name that no variable or
parameter in scope hides, and that a function of the program has, is that
function used as a value wherever it is the root of a place, also as the
target of an assignment, which the compiler rejects since a function is no
place. A call of the function is no such use.
:::

:::readable MojoGrimoire.Parse.stdRange (fingerprint := "12363406301872528563")
*Definition: the standard library's `range`.* A call of `range` calls
the standard library's when no variable or parameter in scope, and no
struct or function of the program, is named `range` (#176); the second
half is the checker's own test, `builtinRange`.
:::

:::readable MojoGrimoire.Parse.Place.outside MojoGrimoire.Parse.Expr.outside MojoGrimoire.Parse.Expr.listOutside (fingerprint := "8847978526604796617")
*Definition: constructs in an expression.* The first construct outside
the subset in an expression, in the order of its text, is a string
literal, a call of the standard library's `range`, or a function of the
program used as the root of a place, at any depth, also in the index of
a place. The one argument of
$`\mathsf{List}[T](\mathsf{range}(\ldots))` is the call of `range` that
the subset takes, whose own arguments are checked.
:::

:::readable MojoGrimoire.Parse.foundIn MojoGrimoire.Parse.Stmt.outside MojoGrimoire.Parse.Stmt.blockOutside (fingerprint := "16916885560223471307")
*Definition: constructs in a block.* The statements are walked in the
order of the file, each before the statements it holds, and numbered so;
the walk stops at the first statement that holds a construct. A
$`\mathsf{var}~x` or $`\mathsf{ref}~x` brings $`x` into scope after its
initializer, for the rest of its block. The arguments of the `print`
statement may be string literals, also in $`\_ = \mathsf{print}(\ldots)`,
which is that statement (#250), unless a variable named `print`, or a
struct or a function of the program of that name, makes the statement a
call of it (#244). A $`\mathsf{break}` or $`\mathsf{continue}`
statement is outside the subset wherever it stands.
:::

:::readable MojoGrimoire.Parse.overloadKind MojoGrimoire.Parse.Declared.ty MojoGrimoire.Parse.Declared.signature MojoGrimoire.Parse.Declared.sameName MojoGrimoire.Parse.Declared.selfValid MojoGrimoire.Parse.Declared.valid MojoGrimoire.Parse.Declared.fieldwiseOf MojoGrimoire.Parse.Declared.repeatsFieldwise MojoGrimoire.Parse.overloads MojoGrimoire.Parse.overloadOutside (fingerprint := "6291806596492517106")
*Definition: overloads.* Two declarations of one name, two free
functions or two methods of one struct, match when their parameters but
the `out` ones match in order, in type, with `Self` as the struct, and in
the kind of their convention: `imm` and `mut` are one kind, `var` and
`deinit` another, and `ref` a third. The compiler rejects a match as a
redefinition, whatever the names and the results, and the checker keeps
its error; where an `out` parameter is involved it accepts some matches,
by rules not yet settled (#417), which keep the checker's error too. An
`__init__` of a `@fieldwise_init` struct that repeats the synthesized
initializer (`fieldwiseOf`, `Declared.repeatsFieldwise`, with `Self` as
the struct) is rejected too, and keeps the checker's `duplicate` (#449);
an overload of the synthesized one is not excluded yet (#417). The
declarations of a name are overloads when no two match, none repeats the
synthesized initializer, each is one the
compiler takes alone, and the name is no free `main`, no destructor's
(`__deinit__` or `__del__`), no struct's, no field's of the method's
struct, and not that of a method of a struct declared twice. The first
overload is the declaration, in the order of the file, that repeats such
a name, reported at the line of its `def`; each name is decided once, at
its first repeat.

The compiler takes a declaration alone when its parameters have distinct
names; its parameters and its result have types of the program, which
`Self` outside a struct, `List[None]` and a function are not; it has one
`out` parameter at most, and none beside a result; a `deinit` parameter
only in a method, of its struct's type; an `out self` only in `__init__`;
a method's first parameter is its `self`, of its struct's type, `out` in
`__init__` and of another convention elsewhere (`selfValid`); an origin
names parameters passed as locations; and an operator method has its
operator's number of operands. Where the checker is stricter than the
compiler in one of these, the name keeps the checker's error, never
exit 3.
:::

:::readable MojoGrimoire.Parse.FunDecl.outside MojoGrimoire.Parse.outsideSubset MojoGrimoire.Parse.Outside.first MojoGrimoire.Parse.parseSubset (fingerprint := "13334743645052566537")
*Definition: constructs in a program.* The functions, methods,
initializers and destructors are walked in the order of the file, each
with its parameters in scope, and the first construct is reported at the
line that the parser recorded for its statement. `parseSubset` parses a
file, fails with its syntax error or the first construct outside the
subset, an overload or one in a body, whichever comes first in the file,
the overload on a tie, and otherwise gives the program that `parse`
gives. The driver
reports the construct as `outside the subset: line N: MESSAGE`, with
exit 3 (#180).
:::
