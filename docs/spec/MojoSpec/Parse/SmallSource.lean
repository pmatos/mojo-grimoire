import VersoManual
import MojoGrimoire.Parse.SmallSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Small functions of the library: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.smallSource MojoGrimoire.Parse.besideTypes MojoGrimoire.Parse.smallTokens
*Rule: small functions of the library.* A file that imports one of these names has
the declaration of it above. The build is the one that the section on questions
about the build describes, so `optimization_level` is 3,
`debug_level` is `none`, and `get_defined_string[A, d]()` and
`get_defined_dtype[A, d]()` are $`d`. What
`breakpoint()` does has no meaning here. `sep` of `std.os` and `dir_separator` of
`std.pathlib.path` are the text `/`. `InlineLevel` has four members, `automatic`,
`always`, `nodebug` and `never`, and needs no import. A constant or a parameter may
hold one, for a decorator `@inline(e)`.
An `AddressSpace` holds a number, which `value()` gives as a `SIMDLength`, and prints as its name,
such as `AddressSpace.shared`, or as `AddressSpace(7)`. A
`CallingConvention` is the type of what a function says in `abi("C")`. It is made of a text, also
implicitly: with `var x: CallingConvention`, the value `"C"` converts and `1` is `typeMismatch`, and
`CallingConvention()` is `noMatchingInit`. A `RawFileDescriptor` is made of an `Int`. An
`OriginSet` has no value that a program can write.
`abort()` and `abort(m)`, for a text $`m`, are of the type `Never` and end the
program. What the machine then reports has no meaning here.
`num_logical_cores()`, `num_physical_cores()` and `num_performance_cores()` of `std.sys` ask the
machine that runs the program, as its clock is asked, so compile-time code that calls
one is `failedEvaluation`. The machine here has one processor.
:::

:::readable MojoGrimoire.Parse.debugAssertSource MojoGrimoire.Parse.messageCounts
*Rule: `debug_assert`.* Every file has `debug_assert(c, m, …)`, which takes a
condition and any number of values to print. It is off: the condition and the
values are computed, and nothing is checked. `debug_assert[assert_mode="safe"]`
is on. When its condition does not hold it ends the program, with a text that
names the file; that end has no meaning here. Any other mode but `none` is a
`violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.locationSource
*Rule: the value of a place.* A `SourceLocation` has the methods `line()`,
`column()` and `file_name()`. `l.prefix(m)` is the text of the place and of
$`m`, and a place prints as `file:line:column`. The name of the file depends on
where the program is, so `?` stands for it here; that of a call with no place is
`<unknown location in parameter context>`.
:::

```pins
MojoGrimoire.Parse.smallSource 5878404082384548693

MojoGrimoire.Parse.besideTypes 17438990138592110737

MojoGrimoire.Parse.smallTokens 526034063477878971

MojoGrimoire.Parse.debugAssertSource 8205078805064006849

MojoGrimoire.Parse.messageCounts 15163528321093109967

MojoGrimoire.Parse.locationSource 11797435863063789987
```
