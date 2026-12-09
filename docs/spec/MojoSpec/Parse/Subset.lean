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

:::moduleDocs
:::

The constructs outside the subset of Mojo that this specification covers.

This specification says nothing of a program outside the subset: it
neither accepts nor rejects it, since Mojo may accept it. Every exclusion
is temporary, since the goal is a specification of the whole of Mojo.
Five constructs are outside the subset today:

- a string literal anywhere but as an argument of a call of the standard
  library's `print`, a statement or a value, also written
  `_ = print(…)`: the subset has no string type, and `print` alone takes
  string literals;
- a call of the standard library's `range` anywhere but as the one
  argument of `List[T](…)`;
- the statements `break` and `continue`, wherever they stand. Each reads
  as a call of a callee of its name (`loopExits`), which no function or
  struct of a program has, since both are keywords;
- a function of the program used as a value, any use of its name but a
  call of it or the target of an assignment, which is an immutable place;
- two functions, or two methods of one struct, of one name that Mojo
  takes as overloads.

Mojo takes two declarations of one name as overloads unless their
parameters, but `out` ones, match in order, in type and in the kind of
their convention: `imm` and `mut` are one kind, `var` and `deinit` one
other, and `ref` a third. Names and results are not compared: a match is
"redefinition of function … with identical signature", or "cannot
overload on return type" or "on argument conventions", an error of the
program that validation reports. An `__init__` that repeats the
synthesized initializer of a `@fieldwise_init` struct is invalid too,
"'S' has an explicitly declared fieldwise initializer", which validation
reports as `duplicate` by a rule of its own
(`MojoGrimoire.Check.repeatsFieldwise`). An `__init__` that is an overload
of the synthesized one is not excluded yet: the last `__init__` stands
alone, in place of the synthesized one. Where an `out` parameter is
involved, Mojo accepts some matches, by rules not yet settled, and
validation reports them too. A free `main` takes no overloads, nor a
destructor, a name that is also a struct's, a field's of the method's
struct, or a method of a struct declared twice, which are invalid; nor do
declarations of which one is invalid alone: a parameter name repeated, a
type that is not one of the program, such as `Self` outside a struct,
`List[None]` or a function, two `out` parameters or one with a result, a
`deinit` one but on a method's parameter of its struct's type, an `out
self` but on `__init__`, a method whose first parameter is not its
`self`, an `__init__` without `out self`, an origin that names no
parameter passed as a location, or an operator method of the wrong number
of operands.

Telling whether `print` and `range` are the standard library's needs the
names in scope: a variable, a parameter, a struct or a function named
`print` makes a `print` call a call of it, whose string arguments are
outside the subset, and one named `range` hides the standard library's
`range`. A destructor's body has `self` alone in scope. Telling
needs no types, so it applies to the program as written, before
inference, which rewrites `p += e` and a `print` statement that is a call
into other forms. Docstrings are no string literals of the program.

The program is outside the subset wherever the construct stands, whatever
other error it has. The first construct in the order of the file is
reported, at the line where the statement that holds it starts, or for an
overload at the line of the `def` that repeats the name, as
`outside the subset: line N: MESSAGE`.

:::readable MojoGrimoire.Parse.Outside MojoGrimoire.Parse.ReadError MojoGrimoire.Parse.outsideString MojoGrimoire.Parse.outsideOutSelf MojoGrimoire.Parse.outsideRange MojoGrimoire.Parse.outsideLoopExit MojoGrimoire.Parse.outsideFunValue MojoGrimoire.Parse.outsideOverload MojoGrimoire.Parse.outSelfOutside MojoGrimoire.Parse.loopExit (pin := MojoGrimoire.Parse.loopExits)
*Definition: constructs outside the subset.* A construct outside the
subset is reported with the line where the statement that holds it starts
and what it is: a string literal outside `print`, a call of `range`
outside $`\mathsf{List}[T](\ldots)`, a $`\mathsf{break}` or
$`\mathsf{continue}` statement, which reads as a call with no arguments
of a callee of that name (`loopExit`), a function of the program used as
a value, or an overloaded function or method, or a free function with an
`out` parameter named `self` (`outSelfOutside`), which is the result under
the name `self`. The text of a file is no program of the subset when it
has a syntax error or such a construct.
:::

:::readable MojoGrimoire.Parse.funValue
*Definition: a function as a value.* A name that no variable or
parameter in scope hides, and that a function of the program has, is that
function used as a value wherever it is the root of a place. A call of the
function is no such use, nor is the target of an assignment, where the
name denotes a declaration that may not change: validation rejects it as
an immutable place.
:::

:::readable MojoGrimoire.Parse.stdRange
*Definition: the standard library's `range`.* A call of `range` calls
the standard library's when no variable or parameter in scope, and no
struct or function of the program, is named `range`; the second half
is validation's own test, `builtinRange`.
:::

:::readable MojoGrimoire.Parse.Place.outside MojoGrimoire.Parse.Place.outsideTarget MojoGrimoire.Parse.Expr.outside MojoGrimoire.Parse.Expr.listOutside MojoGrimoire.Parse.Expr.listOutsidePrint
*Definition: constructs in an expression.* The first construct outside
the subset in an expression, in the order of its text, is a string
literal outside a call of the standard library's `print`, a call of the
standard library's `range`, or a function of the program used as the root
of a place, at any depth, also in the index of a place. The target of an
assignment is no such construct, since a name may be a function there and
the assignment is rejected as an immutable place; a field, a subscript or a
transfer of one is still walked. The arguments of a
call of the standard library's `print` are walked with its string literals
left out (`listOutsidePrint`). The one argument of
$`\mathsf{List}[T](\mathsf{range}(\ldots))` is the call of `range` that
the subset takes, whose own arguments are checked.
:::

:::readable MojoGrimoire.Parse.foundIn MojoGrimoire.Parse.Stmt.outside MojoGrimoire.Parse.Stmt.blockOutside
*Definition: constructs in a block.* The statements are walked in the
order of the file, each before the statements it holds, and numbered so;
the walk stops at the first statement that holds a construct. A
$`\mathsf{var}~x` or $`\mathsf{ref}~x` brings $`x` into scope after its
initializer, for the rest of its block. The arguments of a call of the
standard library's `print` may be string literals, also in
$`\_ = \mathsf{print}(\ldots)`, which is that statement, unless a
variable named `print`, or a struct or a function of the program of that
name, makes the call a call of it. So may the arguments of a `print` call
used as a value. The target of an augmented assignment is walked as the
target of an assignment. A $`\mathsf{break}` or $`\mathsf{continue}`
statement is outside the subset wherever it stands.
:::

:::readable MojoGrimoire.Parse.overloadKind MojoGrimoire.Parse.Declared.ty MojoGrimoire.Parse.Declared.signature MojoGrimoire.Parse.Declared.sameName MojoGrimoire.Parse.Declared.selfValid MojoGrimoire.Parse.Declared.valid MojoGrimoire.Parse.Declared.fieldwiseOf MojoGrimoire.Parse.Declared.repeatsFieldwise MojoGrimoire.Parse.overloads MojoGrimoire.Parse.overloadOutside
*Definition: overloads.* Two declarations of one name, two free
functions or two methods of one struct, match when their parameters but
the `out` ones match in order, in type, with `Self` as the struct, and in
the kind of their convention: `imm` and `mut` are one kind, `var` and
`deinit` another, and `ref` a third. A match is an invalid
redefinition, whatever the names and the results, which validation
reports; where an `out` parameter is involved Mojo accepts some matches,
by rules not yet settled, which validation reports too. An
`__init__` of a `@fieldwise_init` struct that repeats the synthesized
initializer (`fieldwiseOf`, `Declared.repeatsFieldwise`, with `Self` as
the struct) is invalid too, validation's `duplicate`; an overload of
the synthesized one is not excluded yet. The
declarations of a name are overloads when no two match, none repeats the
synthesized initializer, each is valid
alone, and the name is no free `main`, no destructor's
(`__deinit__` or `__del__`), no struct's, no field's of the method's
struct, and not that of a method of a struct declared twice. The first
overload is the declaration, in the order of the file, that repeats such
a name, reported at the line of its `def`; each name is decided once, at
its first repeat.

A declaration is valid alone when its parameters have distinct
names; its parameters and its result have types of the program, which
`Self` outside a struct, `List[None]` and a function are not; it has one
`out` parameter at most, and none beside a result; a `deinit` parameter
only in a method, of its struct's type; a later `out self` only in
`__init__`; a method's first parameter is its `self`, of its struct's
type, `out` in `__init__`, and of another convention elsewhere or `out`
with no result and a parameter after it of the struct's type, which is its
self argument (`selfValid`); an origin
names parameters passed as locations; and an operator method has its
operator's number of operands. Where validation is stricter than this
in one of them, the name keeps validation's error, and is not outside
the subset.
:::

:::readable MojoGrimoire.Parse.FunDecl.outside MojoGrimoire.Parse.outsideSubset MojoGrimoire.Parse.Outside.first MojoGrimoire.Parse.parseSubset
*Definition: constructs in a program.* The functions, methods,
initializers and destructors are walked in the order of the file, each
with its parameters in scope, and the first construct is reported at the
line recorded for its statement. `parseSubset` reads a
file, fails with its syntax error or the first construct outside the
subset, an overload or one in a body, whichever comes first in the file,
the overload on a tie, and otherwise gives the program that `parse`
gives. The construct is reported as
`outside the subset: line N: MESSAGE`.
:::

```pins
MojoGrimoire.Parse.Outside 11459961351761570382

MojoGrimoire.Parse.ReadError 14870188863103296761

MojoGrimoire.Parse.outsideString 12462135805764742399

MojoGrimoire.Parse.outsideOutSelf 6757449440262919945

MojoGrimoire.Parse.outsideRange 7779921034340739190

MojoGrimoire.Parse.outsideLoopExit 10923529647916313181

MojoGrimoire.Parse.outsideFunValue 12335089312055578591

MojoGrimoire.Parse.outsideOverload 5011035032053785565

MojoGrimoire.Parse.outSelfOutside 11108583560743598299

MojoGrimoire.Parse.loopExit 4830611942021908259

MojoGrimoire.Parse.loopExits 13999457515259845351

MojoGrimoire.Parse.funValue 8318866092176132597

MojoGrimoire.Parse.stdRange 12363406301872528563

MojoGrimoire.Parse.Place.outside 4495519075832003328

MojoGrimoire.Parse.Place.outsideTarget 2352350681029708533

MojoGrimoire.Parse.Expr.outside 6590119276786475740

MojoGrimoire.Parse.Expr.listOutside 11394459118711181127

MojoGrimoire.Parse.Expr.listOutsidePrint 13352508049179557874

MojoGrimoire.Parse.foundIn 5896131624561175104

MojoGrimoire.Parse.Stmt.outside 3033043642082181719

MojoGrimoire.Parse.Stmt.blockOutside 4361355925463642631

MojoGrimoire.Parse.overloadKind 3701804115558699920

MojoGrimoire.Parse.Declared.ty 12533863938375618372

MojoGrimoire.Parse.Declared.signature 3845114809804733302

MojoGrimoire.Parse.Declared.sameName 12349707371772828412

MojoGrimoire.Parse.Declared.selfValid 12075929569616339864

MojoGrimoire.Parse.Declared.valid 13932652708312653598

MojoGrimoire.Parse.Declared.fieldwiseOf 8984692800729364840

MojoGrimoire.Parse.Declared.repeatsFieldwise 136673397622962324

MojoGrimoire.Parse.overloads 15792775566410223696

MojoGrimoire.Parse.overloadOutside 17113907070567992709

MojoGrimoire.Parse.FunDecl.outside 84632644658999873

MojoGrimoire.Parse.outsideSubset 9870871517366746047

MojoGrimoire.Parse.Outside.first 17615288020677969667

MojoGrimoire.Parse.parseSubset 9119267824701762590
```
