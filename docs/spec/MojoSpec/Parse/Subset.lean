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
Eight constructs are outside the subset today:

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
- the overloads of a name that the subset does not resolve: of `print`,
  `len` or `range`, of a method that the language calls by an operator, a
  subscript, a test, a call of a value, a construction or a copy, and of a
  name that a call names ambiguously;
- a `List[…]` or an `Array[…]` whose name a struct of the program takes,
  since the struct takes no type arguments;
- a use of a member of `List` whose types this specification does not
  define yet, such as `index`, `try_index` or `_len`;
- a call of a function that declares `raises` in a function that does
  not, until raising is specified.

The last two need the types of the program, and are the section "Members
and calls that the types find".

Which repeated declarations Mojo takes as overloads, and which of them the
subset keeps, is the section "Overloads the subset keeps". A repeated
name that Mojo rejects as a redefinition is an error of the program that
validation reports, as `duplicate`.

Telling whether `print` and `range` are the standard library's needs the
names in scope: a variable, a parameter, a struct or a function named
`print` makes a `print` call a call of it, whose string arguments are
outside the subset, and one named `range` hides the standard library's
`range`. A destructor's body has `self` alone in scope. Telling
needs no types, but for an overload that a call names ambiguously and the
last two constructs, so it
applies to the program as written, before inference, which rewrites `p += e` and a `print` statement that is a call
into other forms. Docstrings are no string literals of the program.

The program is outside the subset wherever the construct stands, whatever
other error it has. The first construct in the order of the file is
reported, at the line where the statement that holds it starts, or for an
overload at the line of the `def` that repeats the name, as
`outside the subset: line N: MESSAGE`.

:::readable MojoGrimoire.Parse.outSelfOutside MojoGrimoire.Parse.loopExit (pin := MojoGrimoire.Parse.loopExits)
*Definition: two constructs found without their bodies.* A
$`\mathsf{break}` or $`\mathsf{continue}` statement reads as a call with
no arguments of a callee of that name (`loopExit`), which names the
construct. A free function with an `out` parameter named `self`
(`outSelfOutside`) is outside the subset at its declaration: it is the
result under the name `self`.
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

:::readable MojoGrimoire.Parse.overloadOutside
*Definition: overloads outside the subset.* The declarations of a name
that are overloads (`overloads`) are outside the subset when the subset
does not resolve their calls (`resolvedName`), or when a call of the program,
once inferred, names them ambiguously (`ambiguousOverloads`). The first
such overload is the declaration, in the order of the file, that repeats
the name, reported at the line of its `def`; each name is decided once, at
its first repeat.
:::

:::readable MojoGrimoire.Parse.FunDecl.outside MojoGrimoire.Parse.outsideSubset MojoGrimoire.Parse.parseSubset
*Definition: constructs in a program.* The functions, methods,
initializers and destructors are walked in the order of the file, each
with its parameters in scope, and the first construct is reported at the
line recorded for its statement. `parseSubset` reads a file, fails with
its syntax error or the first construct outside the subset, a type
argument, an overload, one in a body or one that the types find in a body
(`typedOutsideSubset`), whichever comes first in the file, in that order
on a tie, and otherwise gives the
program that `parse` gives. The construct is reported as
`outside the subset: line N: MESSAGE`.
:::

```pins
MojoGrimoire.Parse.outSelfOutside 11108583560743598299

MojoGrimoire.Parse.loopExit 4830611942021908259

MojoGrimoire.Parse.loopExits 13999457515259845351

MojoGrimoire.Parse.funValue 8318866092176132597

MojoGrimoire.Parse.stdRange 12363406301872528563

MojoGrimoire.Parse.Place.outside 7600444949696569867

MojoGrimoire.Parse.Place.outsideTarget 2352350681029708533

MojoGrimoire.Parse.Expr.outside 2434771343058353357

MojoGrimoire.Parse.Expr.listOutside 13422048884796963603

MojoGrimoire.Parse.Expr.listOutsidePrint 132457679067947506

MojoGrimoire.Parse.foundIn 5896131624561175104

MojoGrimoire.Parse.Stmt.outside 13001054997274933793

MojoGrimoire.Parse.Stmt.blockOutside 6612200030747391726

MojoGrimoire.Parse.overloadOutside 6462986082105496250

MojoGrimoire.Parse.FunDecl.outside 84632644658999873

MojoGrimoire.Parse.outsideSubset 2358125930327192731

MojoGrimoire.Parse.parseSubset 10654269918683853890
```
