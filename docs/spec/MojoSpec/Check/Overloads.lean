import VersoManual
import MojoGrimoire.Check.Overloads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.Overloads` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Overload resolution: readable blocks" =>

:::moduleDocs
:::

Which declaration of an overloaded name a call runs: the one that fits
its arguments best, as Mojo picks it.

:::readable MojoGrimoire.Check.ArgForm MojoGrimoire.Check.ResArg MojoGrimoire.Check.Candidate MojoGrimoire.Check.Score MojoGrimoire.Check.Pick MojoGrimoire.Check.argConversions MojoGrimoire.Check.ResArg.untypedLiteral MojoGrimoire.Check.ResArg.keepsLiteral MojoGrimoire.Check.memoryMismatches MojoGrimoire.Check.argMismatches MojoGrimoire.Check.ResArg.madeTemporary MojoGrimoire.Check.convertedMismatches MojoGrimoire.Check.originBindings MojoGrimoire.Check.boundParams MojoGrimoire.Check.scoreArgs MojoGrimoire.Check.candidateScore MojoGrimoire.Check.Score.better MojoGrimoire.Check.pickScored MojoGrimoire.Check.pickOverload MojoGrimoire.Check.Given MojoGrimoire.Check.Given.rank MojoGrimoire.Check.Given.empty MojoGrimoire.Check.defaultArg MojoGrimoire.Check.pickBound MojoGrimoire.Check.candidatesIn MojoGrimoire.Check.funCandidates MojoGrimoire.Check.methodCandidates MojoGrimoire.Check.ResArg.outsideMemory MojoGrimoire.Check.rejectsLiteral

```grammar MojoGrimoire.Check.ArgForm
a
place    \mathsf{place}
value    \mathsf{value}
transfer \mathsf{transfer}
```

```grammar MojoGrimoire.Check.ResArg
a
ty       \mathsf{ty}
form     \mathsf{form}
litFit   \mathsf{litFit}
constant \mathsf{constant}
copied   \mathsf{copied}
number   \mathsf{number}
hasTrait \mathsf{hasTrait}
wraps    \mathsf{wraps}
initializes \mathsf{initializes}
inMemory \mathsf{inMemory}
changes  \mathsf{changes}
asLiteral \mathsf{asLiteral}
given    \mathsf{given}
```

```grammar MojoGrimoire.Check.Candidate
c
name     \mathsf{name}
fd       \mathsf{fd}
static   \mathsf{static}
implicit \mathsf{implicit}
```

```grammar MojoGrimoire.Check.Score
s
conversions  \mathsf{conversions}
literals     \mathsf{literals}
pack         \mathsf{pack}
mismatches   \mathsf{mismatches}
star         \mathsf{star}
bindings     \mathsf{bindings}
static       \mathsf{static}
fails        \mathsf{fails}
implicit     \mathsf{implicit}
```

```grammar MojoGrimoire.Check.Given
g
xs        \mathsf{xs}
keywords  \mathsf{keywords}
converted \mathsf{converted}
```

```grammar MojoGrimoire.Check.Pick
p
one        \mathsf{one}
noneFit    \mathsf{noneFit}
ambiguous  \mathsf{ambiguous}
```

*Definition: how a call fits a candidate.* An argument is a place that
may or may not change, a value, or a transfer, which passes as a value;
an `Int` element of an `Int` is a place that may change, whatever its
variable,
and a call that returns a reference is a place, which may change when
what it points into may. A candidate is a declaration and the name the call names it by. An
argument fits a parameter of its type. A function argument also fits
a type to which its name could convert. Adding `raises` to the function
type counts as one implicit conversion. Renaming parameters, even in
nested function types, and changing a read parameter to `mut` or `var`
cost nothing. An integer literal is an $`\mathsf{Int}`, and fits a parameter of
another number type with one implicit conversion, as a $`\mathsf{Bool}` does a
boolean scalar. So `f(5)` is ambiguous between `Int8` and `Int16`. A quoted literal
is a `String` for free, and a `StaticString` or a `StringSpan` with one conversion, so
`f("a", 1)` is ambiguous between `(StaticString, Int)` and `(String, Float64)`. A
`StaticString` is a `StringSpan` at no cost, and a view fits any type of a view of the same elements that
names an origin (`sameElements`): whether the origins agree is asked of the selected declaration. The conversion of any value but a literal
counts twice (`valueConversion`), such as that of a `String` to a `StringSpan` or of a
`StaticString` to a `String`. What a conversion makes is a temporary whose convention costs nothing, but
no `mut` parameter takes it, and a `ref` one only when the argument is no place and lies outside memory
(`outsideMemory`): a literal, or a value used by value, such as `k + 1`, that no call gives in memory (`convertedMismatches`). The selected call must still allow the actual value
to convert. A list literal with no type of its
own fits, with one implicit conversion, the types that the forms of its
elements fit, as a literal compared with a list does: a list of a type
each element fits, an array of its length too, or an $`\mathsf{Int}`
when its elements are `Int`s, whose initializer checks the literal's
length only once it is picked, so `[1, 2]` fits both `List[Int]` and
`Int`, and `[]` any list. An argument
mismatches its parameter's convention by one when it is a value used by
value, such as an $`\mathsf{Int}`, passed to a `mut`, `var` or `ref`
parameter, which takes it in memory; by one more when it is a temporary, and no such constant,
passed to a `ref` parameter; by two when it is a place passed to a `var`
parameter, which copies it; and by one when it is a temporary passed to
a `read` parameter, but a constant used by value, made of literals and
operators but `and` and `or`, such as `3 + 4` and unlike `a + 1`. Such a constant
mismatches a `ref` parameter by one only. A constant such as
$`\mathsf{True}`, `1 < 2` or `Int(3)` is kept in a place, so to a `var` parameter it mismatches
as a place does; one made of literals of numbers alone is not, nor is one with a `Float64(2.5)` or an
`Int(Int8(3))` in it (`copiedConstant`). A list literal with no type of its
own mismatches a `read` or `ref` parameter by one, and a `var` one by
one when its type is used by value, such as $`\mathsf{Int}`, and
otherwise not at all. A `ref` parameter that is a view mismatches it by two, and when such
a candidate fits best, the call has no matching function (`rejectsLiteral`). A tuple that braces convert to can be called. A `mut`
parameter takes only a place that may change. A candidate's score sums
its arguments' conversions and mismatches, and counts its bound
parameters. Each `ref` one counts three times, since it binds an origin and whether
that may change, and so does a view whose type leaves both open, such as
`StringSpan`. One that takes any writer counts twice, since it binds a type. A view whose type says whether it may change counts twice. So `mut`
fits a place better than `ref`, and `read` better than both.
A declaration that may raise and returns its result in registers has one mismatch
of its own ($`\mathsf{ownMismatch}`), so of two that fit equally
well the call runs the one that cannot raise. A static method that a value
calls (`x.f(1)`) has no parameter for the value, which counts all the same as one
more bound parameter, but as no mismatch. When it then ties with an
ordinary method, the ordinary one runs, and so it does in a call through the struct, `S.f(x, 1)`. So with a static `f()` and an
ordinary `f(self)`, a variable calls the ordinary one, and a temporary,
which mismatches the `read` receiver by one, the static one.
Where a candidate has a `*xs` or a `**k` and none of them takes an argument, each counts
as much as the conversion of a literal (`Given.empty`), and so does each closure that converts for a parameter in brackets. The candidate with the fewest conversions, then the one that takes the most
literals as parameters of the types of literals (`ResArg.keepsLiteral`), then one
where neither a `*xs` nor a `**k` takes an argument (`Given.rank`), then the fewest mismatches,
then one without `*xs`, then the fewest bound parameters, and then an initializer not declared `@implicit` runs; none that fits is no matching
call, and a tie on the best score is ambiguous. So `S(1)` runs `__init__(out self, k: Int, *, b: Bool = False)` rather than an
`@implicit` `__init__(out self, n: Int)`, and two that are both `@implicit`, or neither, tie. A method's receiver is
its first argument. The candidates of a call of a free function are its
declarations (`funCandidates`), and those of a method its struct's
methods of that name (`methodCandidates`), when the program declares
more than one, each under a name of its own (`candidatesIn`). If a
comparison trait supplies the same operands and result as a raising
method, only the supplied method competes. A raising comparison with a
different signature remains a candidate. In the same way a default of a trait
takes the calls of a method of the struct with parameters of the same names and types that differs
from it only in that it raises (`displaces`).
An argument for `*xs`, or for a parameter whose type is a parameter in brackets
that may be any type, is taken in memory (`memoryMismatches`). It mismatches a
`read` one by nothing when it is a place of a type that is not used by value, by
two when it is a temporary used by value but no constant, and otherwise by one.
When a call binds its arguments (`pickBound`), a default value that it uses
mismatches as a variable of that type would (`defaultArg`). The last count is then
the number of parameters in brackets, a variadic one counted twice, and two for
each `ref` parameter and each view. The number of the other parameters does not count.
A value of the type $`T` converts to an `Optional[T]`, but not for a `mut` parameter, and
`None` does so for free.
:::

:::readable MojoGrimoire.Check.valueConversion MojoGrimoire.Check.textConversions? MojoGrimoire.Check.ResArg.conversion
*Definition: what a conversion counts.* The conversion of a literal of a number, a text or a list counts
once, and that of any other value twice, whether it is a variable, the result of a call or a constant such as
`True`. So between `f(a: Optional[Int], b: Int)` and `f(a: Int, b: Float64)` the call `f(n, 1)` of a variable
$`n` runs the second, since only the literal is converted there, while `f(2, 1)` converts one literal for
either. A literal of a text is a `String` for free, and a `StaticString` or a `StringSpan` at one. A `String`
becomes a `StringSpan`, and a `StaticString` a `String`, at two. A `StaticString` is a `StringSpan` for free.
:::

:::readable MojoGrimoire.Check.ResArg.wrapped
*Definition: what a conversion makes.* What the conversion of an argument makes counts as a literal if it is passed by
register, so it mismatches a `var` parameter by one and a read one not at all. A value that is kept in memory, such as
an `Optional[String]`, mismatches neither, and an `Optional[Int]`, which holds a value passed by register,
mismatches both by one.
:::

```pins
MojoGrimoire.Check.ArgForm 4183105274622544309

MojoGrimoire.Check.ResArg 2471963178286541490

MojoGrimoire.Check.Score 2382413087705671332

MojoGrimoire.Check.Candidate 13374383352615281585

MojoGrimoire.Check.Pick 3186187803907788269

MojoGrimoire.Check.argConversions 7749371590936623671

MojoGrimoire.Check.ResArg.untypedLiteral 3371242054661784602

MojoGrimoire.Check.argMismatches 7622084855959811952

MojoGrimoire.Check.scoreArgs 16252764819555951612

MojoGrimoire.Check.candidateScore 14126487477508728056

MojoGrimoire.Check.Score.better 11517822082392050247

MojoGrimoire.Check.pickOverload 14734856778276408007

MojoGrimoire.Check.candidatesIn 2898524308185117587

MojoGrimoire.Check.funCandidates 7047399105977546629

MojoGrimoire.Check.methodCandidates 6433642566042341230

MojoGrimoire.Check.ResArg.madeTemporary 3122842139801702111

MojoGrimoire.Check.convertedMismatches 13201703556818313764

MojoGrimoire.Check.pickScored 609729949854432179

MojoGrimoire.Check.pickBound 18006647721690042293

MojoGrimoire.Check.boundParams 1978717908002995374

MojoGrimoire.Check.memoryMismatches 10619299175959420704

MojoGrimoire.Check.defaultArg 17333043125230652461

MojoGrimoire.Check.originBindings 459577715049197537

MojoGrimoire.Check.Given 13709362710253752466

MojoGrimoire.Check.Given.rank 5370710299120219713

MojoGrimoire.Check.Given.empty 16598979391097939842

MojoGrimoire.Check.valueConversion 7316913210544883560

MojoGrimoire.Check.textConversions? 4151665190765768715

MojoGrimoire.Check.ResArg.conversion 8588638293267957103

MojoGrimoire.Check.ResArg.wrapped 17123579797101063575

MojoGrimoire.Check.ResArg.outsideMemory 205535677769155010

MojoGrimoire.Check.rejectsLiteral 16369867493449545833

MojoGrimoire.Check.ResArg.keepsLiteral 13275109513804031957
```
