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

:::readable MojoGrimoire.Check.required MojoGrimoire.Check.unnamed MojoGrimoire.Check.optional MojoGrimoire.Check.optionalStart
*Definition: kinds of parameters.* A parameter of the library takes an argument by
position or by its name, or by position alone, and some may be left out. One where
a search starts is 0 then.
:::

:::readable MojoGrimoire.Check.iteratorParameters
*Table: functions that walk what they are given.* `enumerate` takes `iterable`, and
`start` by keyword only. `map` and `filter` take `iterable` and `function`,
`reversed` takes `value`, `iter` `iterable` and `next` `iterator`. `zip` takes
its arguments by position only.
:::

:::readable MojoGrimoire.Check.numberParameters
*Table: methods of numbers.* The method of an operator names its operand `rhs`, in
place too, as `x.__iadd__(rhs=1)`. The method of an operator the other way round
names it `value`, or `lhs` for a `Bool`, and `__rfloordiv__` names it `rhs`.
`__pow__` takes `exp`, `__rpow__` `base`, `__divmod__` `denominator`, and
`__round__` may take `ndigits`.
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
String have the names that the definitions list, and `write_to` and `write_repr_to` take `writer`, `__hash__` takes
`hasher`. The library states a list's
`append` and `insert` with names, yet they take none by keyword. `Dict(…)` without types takes
`copy` or `move` only.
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

:::readable MojoGrimoire.Check.tupleParameters
*Table: the methods of a tuple.* `reverse` takes nothing and `concat` takes `other`. The method `map` of an optional
value takes `mapper`, and an index of a tuple is `idx`.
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

:::readable MojoGrimoire.Check.lacksMember MojoGrimoire.Check.listOnly
*Rule: a missing method.* A call of a method that the type does not have is an
unknown attribute, whatever its arguments. An array has none of the methods that
change the length of a list or search in it.
:::

:::readable MojoGrimoire.Check.uninitLength
*Definition: a length without values.* `unsafe_uninit_length` is the parameter of
the forms of `resize` and of `List[T](…)` that leave elements with no value.
:::

:::readable MojoGrimoire.Check.unmodelledParameters
*Limit: parameters that are not covered.* The `location` of an assert.
:::

```pins
MojoGrimoire.Check.required 11768511445898191640

MojoGrimoire.Check.unnamed 16173377821051181689

MojoGrimoire.Check.optional 1733006863981918022

MojoGrimoire.Check.formNamed 7611066884927124543

MojoGrimoire.Check.libraryFunction 14295116563258940742

MojoGrimoire.Check.listParameters 16298585929109478478

MojoGrimoire.Check.arrayParameters 2146879076671802695

MojoGrimoire.Check.textParameters 6220142280776134619

MojoGrimoire.Check.libraryMethod 7304289525735663809

MojoGrimoire.Check.lacksMember 15543583105283038392

MojoGrimoire.Check.uninitLength 14685635168910470201

MojoGrimoire.Check.libraryGetter 8160876373639193374

MojoGrimoire.Check.viewParameters 11991657565134504962

MojoGrimoire.Check.mathParameters 8828152430808772598

MojoGrimoire.Check.assertParameters 14237413927124203834

MojoGrimoire.Check.keywordOnly 17585106284451941950

MojoGrimoire.Check.unmodelledParameters 16696965968870481044

MojoGrimoire.Check.systemParameters 1362738923750731608

MojoGrimoire.Check.optionalStart 8360184602742542885

MojoGrimoire.Check.iteratorParameters 9153856807814107726

MojoGrimoire.Check.numberParameters 13220770317524300203

MojoGrimoire.Check.listOnly 18238503291913635311

MojoGrimoire.Check.requiredNames 15396166862337630517

MojoGrimoire.Check.namesArguments 9007493829060242260

MojoGrimoire.Check.iterationParameters 11561592054670394556

MojoGrimoire.Check.tupleParameters 9314789032769576147
```
