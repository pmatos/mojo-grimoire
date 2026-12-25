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

:::moduleDocs
:::

The names, types, argument conventions and operators of the core calculus,
the abstract syntax of the subset of Mojo that this specification covers:
structs and their methods, the argument conventions, moves and copies,
control flow, the number types, `Bool`, `String`, lists, arrays and ranges. They are the leaves of the
abstract syntax, which the next sections build from them.

The core calculus has its own names for its constructs; Mojo's own
spelling of each construct is given beside it.

:::readable MojoGrimoire.Core.Name MojoGrimoire.Core.Name.hidden MojoGrimoire.Core.Name.shown
*Definition: names.* A name $`x` is a string. Variables, fields, functions,
methods and structs are all named by names, and the context says which. In a name
that a program writes in backticks, an ASCII character that no plain name can have, such as a space or
`*`, stands as a character of its own, so that it is never taken for a part of a
name that this specification makes up. The text of a value shows it as written.
:::

:::readable MojoGrimoire.Core.Name.isStart MojoGrimoire.Core.Name.isContinue MojoGrimoire.Core.Name.isIdentifier MojoGrimoire.Core.Name.scanned_isIdentifier
An identifier token begins with a letter or underscore and continues with letters, digits or underscores. The maximal run of these characters from a valid first character always has this spelling.
:::

:::readable MojoGrimoire.Core.Name.loopExits MojoGrimoire.Core.Name.keywords MojoGrimoire.Core.isFunctionTrait MojoGrimoire.Core.isFunctionTrait_hidden MojoGrimoire.Core.Name.isQuoted MojoGrimoire.Core.Name.isQuoted_hidden MojoGrimoire.Core.Name.isStructName
A struct declaration requires a non-keyword identifier after `struct`, or any
name between backticks, as in ``struct `my type`:``. A
function type that is not `thin`, such as `def(Int) -> Int`, is the trait of
the values that a call with these arguments takes. It may stand where the name
of a trait does, as in `def apply[F: def(Int) -> Int](f: F)`. No program
declares it, and its name is its text.
The loop exits `break` and `continue` are keywords. The names `mut`,
`out`, `deinit` and `raises` may each name a struct.
:::

:::readable MojoGrimoire.Core.Effect
*Definition: effects.* A function, and the type of one, has an effect
$`\epsilon`, which says of its calls more than their arguments and result:

```grammar MojoGrimoire.Core.Effect
\epsilon
plain      \cdot
mayRaise   \mathsf{raises}
abiC       \mathsf{abi}(\text{"C"})
abi        \mathsf{abi}(s)
```

With no effect, written $`\cdot`, a call follows Mojo's own conventions and
raises nothing. With $`\mathsf{raises}`, it may raise. With
$`\mathsf{abi}(\text{"C"})`, it follows the conventions of C, so that C code
can call the function, and it raises nothing. A text $`s` that names no
conventions makes a program invalid. Whether a function may raise, as `true`
or `false`, is read as the effect $`\mathsf{raises}` or none.
:::

:::readable MojoGrimoire.Core.ListTraversal MojoGrimoire.Core.Ty MojoGrimoire.Core.FnParams MojoGrimoire.Core.ViewAccess
*Definition: types.* A type $`t` is one of:

```grammar MojoGrimoire.Core.Ty
t
num        \mathit{num}

bool       \mathsf{Bool}
str        \mathsf{StringLiteral}[s]
string     \mathsf{String}
noneType   \mathsf{None}
struct     S
list       \mathsf{List}[t]
listIter   \mathsf{ListIter}[t, k]
array      \mathsf{Array}[t, n]
unknown    \mathord{?}
fn         \mathsf{def}(\mathit{ps})~\mathsf{thin}~\epsilon\to t
```

Here $`\mathit{num}` is a number type: $`\mathsf{Int}`, an integer type of
another width such as $`\mathsf{Int8}`, or the boolean scalar. A rule stated
for an $`\mathsf{Int}` as a value of one lane holds for every number type:
their values are copied, passed, indexed and written in the same way.

$`S` is the name of a struct, $`\mathsf{List}[t]` is a list of
values of type $`t`, whose length may change. A list iterator
$`\mathsf{ListIter}[t, k]` yields elements of that type. Its kind
$`k` selects a forward or backward borrow or a consuming traversal.
An array is written
$`\mathsf{Array}[t, n]` and has exactly $`n` of them.
$`\mathsf{String}` holds a sequence of Unicode scalar values encoded
in UTF-8. It may be empty. $`\mathsf{StringLiteral}[s]` is the type of
a quoted literal whose text is $`s`, so two literals of different text
have different types. It converts implicitly to `String`.
$`\mathsf{None}` is the type of a call to a function that returns nothing.
The symbol $`?` stands for a type that a program leaves implicit.
It remains where inference finds no type. This distinguishes a failed
inference from a result of type $`\mathsf{None}`. $`\mathsf{def}(\mathit{ps})~\mathsf{thin}~\epsilon\to t`
is the type of a function used as a value: its parameters $`\mathit{ps}`,
each with an optional name, a convention and a type, its result $`t`, and
its effect. Mojo writes it `def(x: Int, mut y: Int) thin -> Int`,
and a parameter's name may be left out. A function type with no `thin`
is not a type of the subset.
The kind $`k` may also be that of a view, $`\mathsf{Span}[t]`, which shows
consecutive elements of a list or an array. The kind says whether the view
can change them, or that its origin decides. The kind of a pointer,
$`\mathsf{Pointer}[t, o]`, says whether the pointer can change its target, a
value of type $`t`, and names the origin $`o` of the target.
The kind of a view in a field, $`\mathsf{Span}[t, o]`, names the origin $`o` of the view in the
same way.
:::

:::readable MojoGrimoire.Core.Ty.int MojoGrimoire.Core.Ty.isNum
$`\mathsf{Int}` is the number type of the integer kind $`\mathsf{Int}`.
A type is a number type when it is any $`\mathit{num}`.
:::

:::readable MojoGrimoire.Core.hiddenTy MojoGrimoire.Core.Ty.hidden MojoGrimoire.Core.FnParams.hidden MojoGrimoire.Core.FnParams.hidden_eq_none_iff
*Definition: a hidden type.* A type written as the name $`x` where a
variable of that name is in scope, which hides the type there, is marked
as a struct whose name, $`\$x`, no program can declare, since no name of a
program holds `$`. A program that uses it is rejected as `valueAsType`.
The hidden name of a type is that of such a mark in it, itself or inside its
lists, arrays and the parameters and result of its function types. The
parameters of a function type hide no name exactly when the type of none
of them does.
:::

:::readable MojoGrimoire.Core.literalTy
*Definition: a literal as a type.* An integer literal written where a
type is expected is a value, not a type. It is marked as a hidden type
too, whose name starts with `#`, which no variable's name can. It is
`valueAsType` where a type is expected, and `typeMismatch` as a type
argument, which must be a type (`MojoGrimoire.Check.nameError`).
:::

:::readable MojoGrimoire.Core.Ty.reprTerm MojoGrimoire.Core.FnParams.reprTerm MojoGrimoire.Core.raisesName MojoGrimoire.Core.FnParams.toList MojoGrimoire.Core.FnParams.ofList MojoGrimoire.Core.FnParams.types MojoGrimoire.Core.FnParams.types_nil MojoGrimoire.Core.FnParams.types_cons MojoGrimoire.Core.Ty.ind MojoGrimoire.Core.FnParams.ind
*Definition: the parameters of a function type.* The parameters of a
function type form a list, in order, of their names, conventions and
types, and their types form the list of the types alone. In
`def(Int) raises E -> Int` the type `E` of the errors stands after the
parameters, as an entry with a name that no program can write. A type is
written as the term that builds it. A property holds of every type when it
holds of each kind of type, given that it holds of the types inside it,
also of the parameters and the result of a function type.
:::

:::readable MojoGrimoire.Core.Ty.byValue
*Definition: values used by value.* Mojo copies a number, a
$`\mathsf{Bool}`, a $`\mathsf{None}`, a pointer or a function value where it would otherwise use its location: when it is
passed to a `read` parameter, and when it is transferred with `^`, which
does not move it.
:::

:::readable MojoGrimoire.Core.Conv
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
  must initialize it. `self` of `__init__` has it, and so may one other
  parameter of a function, whose value is then the function's result.
* $`\mathsf{deinit}`: the parameter's value is being destroyed, as `self`
  of `__deinit__` is.
:::

:::readable MojoGrimoire.Core.UnOp
*Definition: unary operators.*

```grammar MojoGrimoire.Core.UnOp
\mathit{unop}
neg  -
not  \mathsf{not}
truth  \mathsf{truth}
invert  \sim
pos  +
cast  \mathit{num}
```

$`-` negates a number, $`+` gives it unchanged, and $`\mathsf{not}` negates
the truth of a $`\mathsf{Bool}`, a number, a $`\mathsf{String}` or a list. $`\sim` inverts its operand. For a struct, `not` also
uses inversion on the result of a test whose $`\mathtt{\_\_bool\_\_}` does not give a
$`\mathsf{Bool}`. $`\mathsf{truth}\ e` is no Mojo syntax: it
is the test $`e\texttt{.\_\_bool\_\_()}` of a number, a $`\mathsf{String}` or a list,
which a program leaves implicit for an operand of $`\mathsf{and}` or
$`\mathsf{or}` beside one of another type, for a condition, and for the conversion
$`\mathsf{Bool}(e)`. The operator that is a
number type converts a number or a $`\mathsf{Bool}` to it, as
$`\mathsf{Int8}(e)` does.
:::

:::readable MojoGrimoire.Core.UnOp.isArithmetic
The signs and the conversions take their operand by value. The other unary
operators take a place where it is, without a copy.
:::

:::readable MojoGrimoire.Core.BinOp
*Definition: binary operators.*

```grammar MojoGrimoire.Core.BinOp
\mathit{binop}
add,sub,mul,floorDiv,mod  + \mid - \mid * \mid /\!/ \mid \%
div,pow,matMul            / \mid {*}{*} \mid @
bitAnd,bitOr,bitXor       \& \mid {|} \mid \hat{}
shiftLeft,shiftRight      {<}{<} \mid {>}{>}

lt,le,gt,ge,eq,ne         < \mid {\le} \mid > \mid {\ge} \mid {=}{=} \mid {!}{=}
and,or                    \mathsf{and} \mid \mathsf{or}
```

The first row is arithmetic, where $`/\!/` is division rounded
towards negative infinity, the Lean's `floorDiv`, and $`\%` its remainder.
The second row holds true division, the power and `@`, which only a struct
gives a meaning, the third the bitwise
operators and the fourth the shifts. The row after them compares two values. $`\mathsf{and}` and $`\mathsf{or}`
short-circuit, as in Mojo: the right operand is evaluated only when the left
one does not decide the result.
:::

:::readable MojoGrimoire.Core.BinOp.ofMethod MojoGrimoire.Core.BinOp.arith
*Definition: a comparison method's operator.* The comparison that a method
name stands for: `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__` and
`__ne__`.

*Definition: integer arithmetic.* Each operator of the first row is a
function on the integers, before any wrapping to the width of a type: $`/\!/` rounds
toward negative infinity and $`\%` takes the sign of the divisor, and both
give $`0` for a zero divisor, as Mojo defines them. Constant indices and
execution use the same functions.
:::

:::readable MojoGrimoire.Core.BinOp.floatOp? MojoGrimoire.Core.BinOp.floatCmp?
*Definition: operators of floating-point numbers.* The operators `+`, `-`,
`*`, `/`, `//` and `%` are the operations of floating-point arithmetic, and
the six comparisons its comparisons. A power has rules of its own.
:::

:::readable MojoGrimoire.Core.BinOp.isBitwise MojoGrimoire.Core.BinOp.intOp?
*Definition: operators of integers.* The bitwise operators are `&`, `|` and
`^`. Every operator that computes but `/` is one of the operations of
integers (`MojoGrimoire.Core.IntOp`).
:::

:::readable MojoGrimoire.Core.overloadName MojoGrimoire.Core.baseName MojoGrimoire.Core.overloadIndex MojoGrimoire.Core.noMatchName MojoGrimoire.Core.ambiguousName MojoGrimoire.Core.isNoMatchName MojoGrimoire.Core.isAmbiguousName MojoGrimoire.Core.markedBaseName
*Definition: the names of overloads.* The declarations of an overloaded
name `f` stand under names of their own, in the order of the file: the
first under `f`, and the $`i`-th after it under `f$i`. The name a
declaration was written with drops that index, and a name with no index
is its own. A call of `f` that fits no declaration names `f$?`, and one
that fits two equally well names `f$!`; the name it was written with
drops those two characters. No name written in a program holds `$`.
:::

:::readable MojoGrimoire.Core.wrap
*Definition: wrapping.* An integer wrapped to 64 bits is its residue
modulo $`2^{64}`, taken in $`[-2^{63}, 2^{63})`: $`n + 2^{63}` modulo
$`2^{64}`, less $`2^{63}`. An integer literal expression becomes an
$`\mathsf{Int}` by this wrapping when a value of that type is required.
:::

```pins
MojoGrimoire.Core.Effect 2730019298056416347

MojoGrimoire.Core.ListTraversal 14809375822709497423

MojoGrimoire.Core.Name 1001555193360169021

MojoGrimoire.Core.Name.isStart 2222413559883163121

MojoGrimoire.Core.Name.isContinue 3661293612122695077

MojoGrimoire.Core.Name.isIdentifier 15360539626709646876

MojoGrimoire.Core.Name.scanned_isIdentifier 14910468100224229618

MojoGrimoire.Core.Name.loopExits 17269032901325058248

MojoGrimoire.Core.Name.keywords 16705694696628628281

MojoGrimoire.Core.Name.isStructName 16881778445046898450

MojoGrimoire.Core.Ty 16796035219467713232

MojoGrimoire.Core.hiddenTy 14935599371562778402

MojoGrimoire.Core.Ty.hidden 13299840963217537824

MojoGrimoire.Core.Ty.byValue 17604021515024214853

MojoGrimoire.Core.Conv 11609666784133341925

MojoGrimoire.Core.UnOp 16792506552826566453

MojoGrimoire.Core.BinOp 8793666798771603349

MojoGrimoire.Core.BinOp.ofMethod 9679937071456842821

MojoGrimoire.Core.BinOp.arith 7702598924476327117

MojoGrimoire.Core.wrap 7298779235526811806

MojoGrimoire.Core.overloadName 8839912704566241859

MojoGrimoire.Core.baseName 12391134362860773503

MojoGrimoire.Core.noMatchName 3380364885549218648

MojoGrimoire.Core.ambiguousName 18103193993341619931

MojoGrimoire.Core.isNoMatchName 13470814106124841654

MojoGrimoire.Core.isAmbiguousName 17137597570764382797

MojoGrimoire.Core.markedBaseName 10227330432262050497

MojoGrimoire.Core.FnParams 12854534982196821476

MojoGrimoire.Core.FnParams.hidden 7514722358400523366

MojoGrimoire.Core.FnParams.hidden_eq_none_iff 1883915229137670452

MojoGrimoire.Core.Ty.reprTerm 14597848096336620258

MojoGrimoire.Core.FnParams.reprTerm 16595888365388929767

MojoGrimoire.Core.FnParams.toList 10884502506728447520

MojoGrimoire.Core.FnParams.ofList 10549953213536724867

MojoGrimoire.Core.FnParams.types 15728262738486499939

MojoGrimoire.Core.FnParams.types_nil 15195356372300403144

MojoGrimoire.Core.FnParams.types_cons 17744378389943419913

MojoGrimoire.Core.Ty.ind 17689221694077236596

MojoGrimoire.Core.FnParams.ind 11724309391233600871

MojoGrimoire.Core.literalTy 14173418266466173109

MojoGrimoire.Core.Ty.int 3791865907007715100

MojoGrimoire.Core.Ty.isNum 12161867794184719056

MojoGrimoire.Core.UnOp.isArithmetic 17257487088372860803

MojoGrimoire.Core.BinOp.isBitwise 16844698379398527156

MojoGrimoire.Core.BinOp.intOp? 1238532289112987358

MojoGrimoire.Core.BinOp.floatOp? 15648384349345827958

MojoGrimoire.Core.BinOp.floatCmp? 15168424397533728530

MojoGrimoire.Core.overloadIndex 12694516303182708125

MojoGrimoire.Core.ViewAccess 6625130843439500168

MojoGrimoire.Core.isFunctionTrait 10880191887877660559

MojoGrimoire.Core.isFunctionTrait_hidden 17294979018476109602

MojoGrimoire.Core.Name.hidden 17894118361816213594

MojoGrimoire.Core.Name.shown 17334040007328276788

MojoGrimoire.Core.Name.isQuoted 7378382971305194921

MojoGrimoire.Core.Name.isQuoted_hidden 7670784071727127666

MojoGrimoire.Core.raisesName 10546611502914271099
```
