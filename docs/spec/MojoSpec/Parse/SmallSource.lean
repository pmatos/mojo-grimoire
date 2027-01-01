import VersoManual
import MojoGrimoire.Parse.SmallSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Small functions of the library: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.smallSource MojoGrimoire.Parse.besideTypes MojoGrimoire.Parse.unwrittenName MojoGrimoire.Parse.smallTokens MojoGrimoire.Parse.lockTypes MojoGrimoire.Parse.hiddenLock
*Rule: small functions of the library.* A file that imports one of these names has
the declaration of it above. What else the library declares for it has a name that no program can write. The build is the one that the section on questions
about the build describes, so `optimization_level` is 3,
`debug_level` is `none`, and `get_defined_string[A, d]()` and
`get_defined_dtype[A, d]()` are $`d`. What
`breakpoint()` does has no meaning here. `sep` of `std.os` and `dir_separator` of
`std.pathlib.path` are the text `/`. `InlineLevel` has four members, `automatic`,
`always`, `nodebug` and `never`, and needs no import. A constant or a parameter may
hold one, for a decorator `@inline(e)`. `getuid()` is the number of the user, 0.
A type of locks that another one needs has no name here unless the file imports it.
`PathLike` is the trait of the values that stand for a path: it has one method,
`__fspath__(self) -> String`.
`StackTrace.collect_if_enabled(depth)` gives an empty `Optional[StackTrace]`, as no error has a
trace here.
An `AddressSpace` holds a number, which `value()` gives as a `SIMDLength`, and prints as its name,
such as `AddressSpace.shared`, or as `AddressSpace(7)`. A
`CallingConvention` is the type of what a function says in `abi("C")`. It has two members, `c` and
`mojo`. Of the arguments that a program can write, only a text that names one of them makes one, also
implicitly (`withConventionTexts`): with `var x: CallingConvention`, the value `"C"` converts and `1` is
`typeMismatch`, and `CallingConvention()` is `noMatchingInit`. A `RawFileDescriptor` is made of an `Int`. An
`OriginSet` has no value that a program can write.
`Ordering` has the five orderings of atomic operations as members. Two of them can be compared,
hashed and printed, `print(Ordering.acquire)` as `acquire`. `PrefetchOptions()` says that a
program will read the memory soon, and its methods, such as `for_write()`, give other options.
`time_function(f)` calls $`f`, a function with no parameters and no result, and gives the
nanoseconds that it took.
`abort()` and `abort(m)`, for a text $`m`, are of the type `Never` and end the
program. What the machine then reports has no meaning here.
`num_logical_cores()`, `num_physical_cores()` and `num_performance_cores()` of `std.sys` ask the
machine that runs the program, as its clock is asked, so compile-time code that calls
one is `failedEvaluation`. The machine here has one processor.
:::

:::readable MojoGrimoire.Parse.triviallySource
*Definition: `is_trivially_copyable` and its like.* `is_trivially_copyable[T]`,
`is_trivially_movable[T]` and `is_trivially_deinitable[T]` of `std.traits` are constants of the
type `Bool`, and no functions (`MojoGrimoire.Comptime.conformsTrivially`).
:::

:::readable MojoGrimoire.Parse.debugAssertSource
*Rule: `debug_assert`.* Every file has `debug_assert(c, m, …)`, which takes a
condition and any number of values to print. The condition is a `Bool`, or a
function of no arguments that gives one. One text after a `Bool` may have the
name `message=`. It is off: the condition and the
values are computed, no function is called and nothing is checked. The place that it
reports may be given as `location=`. `debug_assert[assert_mode="safe"]`
is on. When its condition does not hold it ends the program, with a text that
names the file; that end has no meaning here. Any other mode but `none` is a
`violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.locationSource
*Rule: the value of a place.* A `SourceLocation` has the methods `line()`,
`column()` and `file_name()`. `l.prefix(m)` is the text of the place and of
$`m`, and a place prints as `file:line:column`. The name of the file depends on
where the program is. This semantics leaves it open, and writes `?.mojo`. That of a call with no place is
`<unknown location in parameter context>`.
:::

```pins
MojoGrimoire.Parse.smallSource 7319264620179531361

MojoGrimoire.Parse.besideTypes 17438990138592110737

MojoGrimoire.Parse.smallTokens 5731865088828249116

MojoGrimoire.Parse.unwrittenName 3460545662315623382

MojoGrimoire.Parse.lockTypes 5716235741542370628

MojoGrimoire.Parse.hiddenLock 6024936835180792987

MojoGrimoire.Parse.debugAssertSource 4410304240678824124

MojoGrimoire.Parse.locationSource 14681057735090406314

MojoGrimoire.Parse.triviallySource 11726995531052842601
```
