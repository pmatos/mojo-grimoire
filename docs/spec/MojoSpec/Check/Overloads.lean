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

:::readable MojoGrimoire.Check.ArgForm MojoGrimoire.Check.ResArg MojoGrimoire.Check.Candidate MojoGrimoire.Check.Score MojoGrimoire.Check.Pick MojoGrimoire.Check.argConversions MojoGrimoire.Check.ResArg.untypedLiteral MojoGrimoire.Check.argMismatches MojoGrimoire.Check.ResArg.madeTemporary MojoGrimoire.Check.ResArg.outsideMemory MojoGrimoire.Check.ResArg.settles MojoGrimoire.Check.conversionMismatches MojoGrimoire.Check.convertedMismatches MojoGrimoire.Check.boundCount MojoGrimoire.Check.scoreArgs MojoGrimoire.Check.ownMismatch MojoGrimoire.Check.candidateScore MojoGrimoire.Check.Score.better MojoGrimoire.Check.pickScored MojoGrimoire.Check.pickOverload MojoGrimoire.Check.pickBound MojoGrimoire.Check.candidatesIn MojoGrimoire.Check.funCandidates MojoGrimoire.Check.methodCandidates MojoGrimoire.Check.boundParams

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
integer  \mathsf{integer}
literal  \mathsf{literal}
wraps    \mathsf{wraps}
initializes \mathsf{initializes}
```


```grammar MojoGrimoire.Check.Candidate
c
name     \mathsf{name}
fd       \mathsf{fd}
static   \mathsf{static}
```


```grammar MojoGrimoire.Check.Score
s
conversions  \mathsf{conversions}
settled      \mathsf{settled}
mismatches   \mathsf{mismatches}
bindings     \mathsf{bindings}
static       \mathsf{static}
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
boolean scalar. So `f(5)` is ambiguous between `Int8` and `Int16`. A quoted literal becomes a `String` without counting as
a conversion, so `f("a")` prefers `f(a: String)` to a struct that converts from a
`String`. The selected call must still allow the actual value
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
that is not made of literals of numbers alone, as $`\mathsf{True}`, `1 < 2` and `Int(3)` are not,
is kept in a place, so to a `var` parameter it mismatches by two more, as a place does. A list literal with no type of its
own mismatches a `read` or `ref` parameter by one, and a `var` one by
one when its type is used by value, such as $`\mathsf{Int}`, and
otherwise not at all. A `mut`
parameter takes only a place that may change. A candidate's score sums
its arguments' conversions and mismatches, and counts its bound
parameters, each `ref` one twice, since it binds an origin of its own:
so `mut` fits a place better than `ref`, and `read` better than both.
A declaration that may raise has one mismatch of its own, whether or not
the caller may raise ($`\mathsf{ownMismatch}`), so of two that fit equally
well the call runs the one that cannot raise. A static method that a value
calls (`x.f(1)`) has no parameter for the value, which counts all the same as one
more bound parameter, but as no mismatch. When it then ties with an
ordinary method, the ordinary one runs. So with a static `f()` and an
ordinary `f(self)`, a variable calls the ordinary one, and a temporary,
which mismatches the `read` receiver by one, the static one.
The conversion of a literal of a number or a text counts one and that of any other
argument two: so `f(k, 3)` prefers to convert the `3`, and to convert `k` ties with
converting two literals. Less than any conversion is the step from a text literal to
`String`, or from `None` to an optional value ($`\mathsf{settles}`).
The candidate whose conversions count least, then the one with the fewest such steps, then
the fewest mismatches, then the fewest bound parameters runs; none that fits is no matching
call, and a tie on the best score is ambiguous. A method's receiver is
its first argument. The candidates of a call of a free function are its
declarations (`funCandidates`), and those of a method its struct's
methods of that name (`methodCandidates`), when the program declares
more than one, each under a name of its own (`candidatesIn`). If a
comparison trait supplies the same operands and result as a raising
method, only the supplied method competes. A raising comparison with a
different signature remains a candidate.
A value of the type $`T`, or `None`, converts to an `Optional[T]` in one
step, but not for a `mut` parameter.
Whatever the conversion, it makes a temporary (`madeTemporary`). To pass it costs
nothing for a `read` parameter, and one for a `var` or `ref` parameter of a type
used by value (`convertedMismatches`). No `mut` parameter takes it, and a `ref` one does only
when the argument is no place and lies outside memory (`outsideMemory`): a literal, or
a value used by value, such as `k + 1`. So `f(ref a: Optional[Int])` takes `3`, but not
the variable `k`. The conversion costs one more to an `Optional[T]` whose $`T` is used by value (`conversionMismatches`). So `f(3)`
prefers a struct that converts from an $`\mathsf{Int}` to an `Optional[Int]`.
:::

```pins
MojoGrimoire.Check.ArgForm 4183105274622544309

MojoGrimoire.Check.ResArg 12328817209240005681

MojoGrimoire.Check.Candidate 10374754656856043411

MojoGrimoire.Check.Score 10108393349648837915

MojoGrimoire.Check.Pick 3186187803907788269

MojoGrimoire.Check.argConversions 8343910210575900046

MojoGrimoire.Check.ResArg.untypedLiteral 3371242054661784602

MojoGrimoire.Check.argMismatches 1582386927240597410

MojoGrimoire.Check.boundCount 1707506541647821488

MojoGrimoire.Check.scoreArgs 14212083333877142069

MojoGrimoire.Check.candidateScore 12784005245912887127

MojoGrimoire.Check.Score.better 7533305133562496486

MojoGrimoire.Check.pickOverload 14734856778276408007

MojoGrimoire.Check.candidatesIn 2898524308185117587

MojoGrimoire.Check.funCandidates 7047399105977546629

MojoGrimoire.Check.methodCandidates 537157510124173189

MojoGrimoire.Check.ResArg.madeTemporary 5550544041394410082

MojoGrimoire.Check.convertedMismatches 10176434621341742812

MojoGrimoire.Check.pickScored 1398022621155173497

MojoGrimoire.Check.pickBound 16075979531632199838

MojoGrimoire.Check.boundParams 10271204146341960447

MojoGrimoire.Check.ownMismatch 5905166206812730765

MojoGrimoire.Check.ResArg.outsideMemory 10411068817881421268

MojoGrimoire.Check.ResArg.settles 1608468748052764335

MojoGrimoire.Check.conversionMismatches 14163941134386996247
```
