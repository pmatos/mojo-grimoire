import VersoManual
import MojoGrimoire.Core.Types
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Types`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Names, types, conventions and operators: readable blocks" =>

:::moduleDocs (fingerprint := "7844453242366143326")
:::

The names, types, argument conventions and operators of the core calculus,
the abstract syntax of the subset of Mojo that this specification covers:
structs and their methods, the argument conventions, moves and copies,
control flow, `Int`, `Bool`, lists and arrays. They are the leaves of the
abstract syntax, which the next sections build from them.

The core calculus has its own names for its constructs; Mojo's own
spelling of each construct is given beside it.

:::readable MojoGrimoire.Core.Name (fingerprint := "17987575212195285839")
*Definition: names.* A name $`x` is a string. Variables, fields, functions,
methods and structs are all named by names, and the context says which.
:::

:::readable MojoGrimoire.Core.Name.isStart MojoGrimoire.Core.Name.isContinue MojoGrimoire.Core.Name.isIdentifier MojoGrimoire.Core.Name.scanned_isIdentifier (fingerprint := "14051367514778625077")
An identifier token begins with a letter or underscore and continues with letters, digits or underscores. The maximal run of these characters from a valid first character always has this spelling.
:::

:::readable MojoGrimoire.Core.Name.loopExits MojoGrimoire.Core.Name.keywords MojoGrimoire.Core.Name.isStructName (fingerprint := "3577947882826270591")
A struct declaration requires a non-keyword identifier after `struct`. Reserved words include `break` and `continue` even where the subset gives those statements no control-flow rule.
:::

:::readable MojoGrimoire.Core.Ty (fingerprint := "197235755055621481")
*Definition: types.* A type $`t` is one of:

```grammar MojoGrimoire.Core.Ty
t
int        \mathsf{Int}
bool       \mathsf{Bool}
str        \mathsf{Str}
noneType   \mathsf{None}
struct     S
list       \mathsf{List}[t]
array      \mathsf{Array}[t, n]
unknown    \mathord{?}
```

Here $`S` is the name of a struct, $`\mathsf{List}[t]` is a list of
values of type $`t`, whose length may change, and
$`\mathsf{Array}[t, n]` an array of exactly $`n` of them. $`\mathsf{Str}` is the type of string
literals, which a program may only print, and $`\mathsf{None}` the type of a
call to a function that returns nothing. $`?` is no Mojo type: it stands
for a type that a program leaves implicit, and stays where type inference
finds none, so that a failed inference and a real $`\mathsf{None}`
differ.
:::

:::readable MojoGrimoire.Core.hiddenTy MojoGrimoire.Core.Ty.hidden (fingerprint := "11496827655101955311")
*Definition: a hidden type.* A type written as the name $`x` where a
variable of that name is in scope, which hides the type there, is marked
as a struct whose name, $`\$x`, no program can declare, since no name of a
program holds `$`. A program that uses it is rejected as `valueAsType`.
The hidden name of a type is that of such a mark in it, itself or inside its
lists and arrays.
:::

:::readable MojoGrimoire.Core.Ty.byValue (fingerprint := "15121805117193340047")
*Definition: values used by value.* Mojo copies an $`\mathsf{Int}`, a
$`\mathsf{Bool}` or a $`\mathsf{None}` where it would otherwise use its location: when it is
passed to a `read` parameter, and when it is transferred with `^`, which
does not move it.
:::

:::readable MojoGrimoire.Core.Conv (fingerprint := "11609666784133341925")
*Definition: argument conventions.* A convention $`c` says how a parameter
receives its argument:

```grammar MojoGrimoire.Core.Conv
c
read     \mathsf{read}
mutable  \mathsf{mut}
owned    \mathsf{var}
ref      \mathsf{ref}
out      \mathsf{out}
deinit   \mathsf{deinit}
```

* $`\mathsf{read}`, the default, which Mojo writes `imm` or no keyword: the
  parameter is an immutable reference to the caller's value.
* $`\mathsf{mut}`: a mutable reference to the caller's value.
* $`\mathsf{var}`: the parameter owns its value, which the caller transfers
  or copies into it. The Lean calls it `owned`.
* $`\mathsf{ref}`: a reference whose mutability follows the argument's.
* $`\mathsf{out}`: the parameter is uninitialized on entry, and the function
  must initialize it. Only `self` of `__init__` has it.
* $`\mathsf{deinit}`: the parameter's value is being destroyed. Only `self`
  of `__deinit__` has it.
:::

:::readable MojoGrimoire.Core.UnOp (fingerprint := "8648923710348118765")
*Definition: unary operators.*

```grammar MojoGrimoire.Core.UnOp
\mathit{unop}
neg  -
not  \mathsf{not}
truth  \mathsf{truth}
```

$`-` negates an $`\mathsf{Int}`, and $`\mathsf{not}` a $`\mathsf{Bool}`,
an $`\mathsf{Int}` or a list. $`\mathsf{truth}\ e` is no Mojo syntax: it
is the test $`e\texttt{.\_\_bool\_\_()}` of an $`\mathsf{Int}` or a list,
which a program leaves implicit for an operand of $`\mathsf{and}` or
$`\mathsf{or}` beside one of another type, and for a condition.
:::

:::readable MojoGrimoire.Core.BinOp (fingerprint := "3044402931478875106")
*Definition: binary operators.*

```grammar MojoGrimoire.Core.BinOp
\mathit{binop}
add,sub,mul,floorDiv,mod  + \mid - \mid * \mid /\!/ \mid \%
lt,le,gt,ge,eq,ne         < \mid {\le} \mid > \mid {\ge} \mid {=}{=} \mid {!}{=}
and,or                    \mathsf{and} \mid \mathsf{or}
```

The first row is integer arithmetic, where $`/\!/` is division rounded
towards negative infinity, the Lean's `floorDiv`, and $`\%` its remainder.
The second row compares integers. $`\mathsf{and}` and $`\mathsf{or}`
short-circuit, as in Mojo: the right operand is evaluated only when the left
one does not decide the result.
:::

:::readable MojoGrimoire.Core.BinOp.ofMethod MojoGrimoire.Core.BinOp.arith (fingerprint := "10530649214720549027")
*Definition: a comparison method's operator.* The comparison that a method
name stands for: `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__` and
`__ne__`.

*Definition: integer arithmetic.* Each operator of the first row is a
function on the integers, before any wrapping to 64 bits: $`/\!/` rounds
toward negative infinity and $`\%` takes the sign of the divisor, and both
give $`0` for a zero divisor, as Mojo defines them. Constant indices and
execution use the same functions.
:::

:::readable MojoGrimoire.Core.overloadName MojoGrimoire.Core.baseName MojoGrimoire.Core.isOverloadName MojoGrimoire.Core.noMatchName MojoGrimoire.Core.ambiguousName MojoGrimoire.Core.isNoMatchName MojoGrimoire.Core.isAmbiguousName MojoGrimoire.Core.markedBaseName (fingerprint := "16251432561801179073")
*Definition: the names of overloads.* The declarations of an overloaded
name `f` stand under names of their own, in the order of the file: the
first under `f`, and the $`i`-th after it under `f$i`. The name a
declaration was written with drops that index, and a name with no index
is its own. A call of `f` that fits no declaration names `f$?`, and one
that fits two equally well names `f$!`; the name it was written with
drops those two characters. No name written in a program holds `$`.
:::

:::readable MojoGrimoire.Core.wrap (fingerprint := "5192640480932598721")
*Definition: wrapping.* An integer wrapped to 64 bits is its residue
modulo $`2^{64}`, taken in $`[-2^{63}, 2^{63})`: $`n + 2^{63}` modulo
$`2^{64}`, less $`2^{63}`. An integer literal expression becomes an
$`\mathsf{Int}` by this wrapping when a value of that type is required.
:::
