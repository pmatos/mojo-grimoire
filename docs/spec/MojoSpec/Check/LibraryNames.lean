import VersoManual
import MojoGrimoire.Check.LibraryNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.LibraryNames` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Names of the library's parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.required MojoGrimoire.Check.unnamed MojoGrimoire.Check.optional
*Definition: kinds of parameters.* A parameter of the library takes an argument by
position or by its name, or by position alone, and some may be left out.
:::

:::readable MojoGrimoire.Check.formNamed MojoGrimoire.Check.requiredNames MojoGrimoire.Check.libraryFunction MojoGrimoire.Check.listParameters MojoGrimoire.Check.arrayParameters MojoGrimoire.Check.viewParameters MojoGrimoire.Check.textParameters MojoGrimoire.Check.namesArguments MojoGrimoire.Check.libraryMethod
*Table: the names.* `len`, `Int`, `Bool` and `Error` take `value`; `range` takes
`end`, `start` and `end`, or `start`, `end` and `step`; `min` and `max` take
one value as `x`, and more than one by position only. `abs` and `repr` take
`value`; `round` takes `number` and `ndigits`; `divmod` takes `numerator` and
`denominator`; `pow` takes `base`, `exp` and `mod`; `swap` takes `lhs` and
`rhs`; `deinit` takes `value`; `any` and `all` take `iterable`, or `value` for one number; `sort` takes
`span` and `cmp_fn`; `chr` takes `c`, `ord` `s`, `ascii` `value`, `atol`
`str_slice` and `base`, and `atof` `str_slice`. `hex`, `bin` and `oct` take their number by position only,
and `prefix` by keyword only. `exit` takes nothing, or `code`.
`unsafe_memcpy` and `unsafe_memmove` take `dest`, `src` and `count` by keyword only,
and the other functions on memory take their arguments by position too. The methods of a list, an array, a view and a
String have the names that the definitions list. The library states a list's
`append` and `insert` with names, yet they take none by keyword.
:::

:::readable MojoGrimoire.Check.mathParameters MojoGrimoire.Check.assertParameters MojoGrimoire.Check.systemParameters MojoGrimoire.Check.keywordOnly
*Table: the names in the modules that a program imports.* The definitions
list them. The functions of `std.bit` take `val`, and those that turn bits `x`.
`getenv` takes `name` and `default`, `setenv` `name`, `value` and `overwrite`,
`unsetenv` `name`, and `sleep` `sec`.
`gcd` and `lcm` take no keyword. `isclose` and `assert_almost_equal` take
`rtol`, `atol` and `equal_nan` by keyword only. The asserts of two values take
`lhs` and `rhs`, those of one take `val`, and each may take `msg`.
:::

:::readable MojoGrimoire.Check.iterationParameters
*Table: the names in `std.itertools`.* `repeat` takes `times` by keyword only. The
iterables of `product` are `iterable_a` to `iterable_d`.
:::

:::readable MojoGrimoire.Check.libraryGetter
*Table: indices.* The one index of a list, an array, a view, a number or a
`range` is named `idx`, and a text has a getter that takes `byte`. A slice
is given by position only.
:::

:::readable MojoGrimoire.Check.lacksMember
*Rule: a missing method.* A call of a method that the type does not have is an
unknown attribute, whatever its arguments.
:::

:::readable MojoGrimoire.Check.uninitLength MojoGrimoire.Check.unmodelledParameters
*Limit: parameters that are not covered.* `resize(unsafe_uninit_length=n)` on a
list, which leaves elements with no value, and the `location` of an assert.
:::

```pins
MojoGrimoire.Check.required 11768511445898191640

MojoGrimoire.Check.unnamed 16173377821051181689

MojoGrimoire.Check.optional 1733006863981918022

MojoGrimoire.Check.formNamed 7611066884927124543

MojoGrimoire.Check.libraryFunction 12626739577450029496

MojoGrimoire.Check.listParameters 3007247097644048170

MojoGrimoire.Check.arrayParameters 9545587920596269893

MojoGrimoire.Check.textParameters 10174884312984717890

MojoGrimoire.Check.libraryMethod 16339195440717859338

MojoGrimoire.Check.lacksMember 2898916489738965010

MojoGrimoire.Check.uninitLength 14685635168910470201

MojoGrimoire.Check.libraryGetter 8160876373639193374

MojoGrimoire.Check.viewParameters 2032114059515036294

MojoGrimoire.Check.mathParameters 8828152430808772598

MojoGrimoire.Check.assertParameters 14237413927124203834

MojoGrimoire.Check.keywordOnly 17585106284451941950

MojoGrimoire.Check.unmodelledParameters 6604695525728762356

MojoGrimoire.Check.systemParameters 1362738923750731608

MojoGrimoire.Check.requiredNames 15396166862337630517

MojoGrimoire.Check.namesArguments 14283987850627725048

MojoGrimoire.Check.iterationParameters 11561592054670394556
```
