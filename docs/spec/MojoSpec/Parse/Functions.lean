import VersoManual
import MojoGrimoire.Parse.Functions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls of the prelude's functions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.argumentFor MojoGrimoire.Parse.callFor
*Rule: the type of the arguments.* The first argument gives the type $`T` of
a call of `min`, `max`, `round`, `divmod` and `pow`: a literal has the type
that a variable holding it has. Every later argument for a parameter of type
$`T` has that type or converts to it, as a literal does, or a value that an
`@implicit` initializer of $`T` takes, or a `SIMDLength` for a number type. A literal that fills a vector type $`T` does so too. So `min(a, 1)` is a call for an `Int8`
named `a`, and `min(1, a)` is `noMatchingInit`. The type that the context
expects does not count.
:::

:::readable MojoGrimoire.Parse.comparedAndCopied MojoGrimoire.Parse.walksTruths MojoGrimoire.Parse.walksTruths.boolable MojoGrimoire.Parse.ordersValues MojoGrimoire.Parse.TyEnv.sortCall MojoGrimoire.Parse.TyEnv.blockCall MojoGrimoire.Parse.TyEnv.fittingCall
*Rule: the types that each function takes.*

- `min` and `max` take one or more values of a type that is `Comparable`
  and `Copyable`. Two numbers of a format that has no `+` are a
  `violatedConstraint`.
- `abs` takes a number, or a value of a struct that is `Absable`.
- `round` takes a number or a vector, and may take an `Int`, the number of digits.
  It also takes a value of a struct that is `Roundable`.
- `divmod` takes two numbers of one type, and `pow` takes three integers of
  one type. `pow` of two numbers is the operator `**`.
- `swap` takes two places of one type that is `Movable`.
- `deinit` takes one value of a type that is `Deinitable`, and destroys it.
- `any` and `all` take a range, a list or an array whose elements can be
  tested for truth, or one number.
- `hex`, `bin` and `oct` take an integer or a `Bool`, which counts as 0
  or 1. `chr` takes an `Int`.
- `assert` takes a `Bool`, and a message that can be printed.
- `repr` takes a value that `print` can write. Of a view it also tells whether
  the view may change its elements (`TyEnv.shownTy`).
- `exit` takes a number, a `Bool` or a value of a struct that is `Intable`.
- `prefetch` takes a pointer to a number, one that can change it when the options say
  that the program will write.
- `sort` takes a list or an array in a place that can change, or a view that
  can change its elements. The elements
  are `Copyable`, and `Comparable` unless a function follows, which takes two
  of them by `read`, gives a `Bool` and does not raise.
- `alloc` takes a `Layout` and `dealloc` an `Allocation` (`memoryCall`).
- A function that copies, moves or compares memory takes two pointers to values of one
  type and an `Int`, the number of values. The first pointer can change its target, unless
  the function compares. `unsafe_memset` takes a `UInt8` in place of the second.
  `unsafe_uninit_copy_n` needs values that can be copied (`TyEnv.blockCall`).
:::

:::readable MojoGrimoire.Parse.TyEnv.shownTy
*Definition: whether a view may change its elements.* It may when the place whose elements it
shows may change where the view is taken. A slice of a list or an array that may not change
only reads. A parameter of the type `Span[T, _]` says neither, as each caller decides, so its
representation is outside the subset.
:::

:::readable MojoGrimoire.Parse.TyEnv.numbersCall MojoGrimoire.Parse.TyEnv.mathCall MojoGrimoire.Parse.divisorOfNone MojoGrimoire.Parse.TyEnv.assertCall
*Rule: the types that the imported functions take.* Here too the first
argument gives the type, and the later ones convert to it.

- The section on the types of the functions of numbers says what the other
  functions of `std.math` and those of `std.bit` take: numbers, or vectors of
  them. A literal or a number of the type of the lanes stands for a vector with
  that value in every lane.
- `gcd`, `lcm`, `factorial`, `comb` and `perm` take values of the type `Int`.
- `assert_equal` and `assert_not_equal` take two values of a type that is
  `Equatable` and that `print` can write. `assert_true` and `assert_false` take
  one that can be tested for truth, and `assert_almost_equal` two
  floating-point numbers. A message may follow, which is a `String`.
:::

:::readable MojoGrimoire.Parse.TyEnv.systemCall
*Rule: the environment and the clock.* The texts that `getenv`, `setenv` and
`unsetenv` take are of the type `String`, and `overwrite` is a `Bool`. `sleep`
takes an `Int` or a `Float64`. A parameter that owns its value takes a variable by
a transfer, or a copy of it.
:::

:::readable MojoGrimoire.Parse.TyEnv.functionCall MojoGrimoire.Parse.libraryNames MojoGrimoire.Parse.unmet
*Rule: a call that no declaration takes.* It is `noMatchingInit`, except for
a function with one declaration, whose error names the argument
that does not fit, or is a `violatedConstraint` for numbers of the wrong
kind. A call that makes an iterator is taken as the loop over it takes it, and is a value anywhere else (`TyEnv.iteratorValue`).
A function that the program declares hides the prelude's
function of its name.
:::

:::readable MojoGrimoire.Parse.typedFunctions MojoGrimoire.Parse.explicitFunction
*Rule: a type written in brackets.* `max[T](x, y)`, and `min`, `abs`,
`divmod`, `swap`, `any`, `all` and `repr` in the same way, name the type of all the arguments,
which convert to it. In `alloc[T](l)` and `dealloc[T](a)` it is that of the values in
memory. Anything but a type in the brackets is
`noMatchingInit`, and so are brackets after any other function here.
:::

```pins
MojoGrimoire.Parse.argumentFor 371879715105079580

MojoGrimoire.Parse.callFor 5274875007899077902

MojoGrimoire.Parse.comparedAndCopied 8740719146198896634

MojoGrimoire.Parse.walksTruths 1219734880488384945

MojoGrimoire.Parse.walksTruths.boolable 45647587282034914

MojoGrimoire.Parse.ordersValues 5415034510323915957

MojoGrimoire.Parse.TyEnv.sortCall 7766441371435689567

MojoGrimoire.Parse.TyEnv.fittingCall 9680313558131738680

MojoGrimoire.Parse.TyEnv.functionCall 8522548010353880977

MojoGrimoire.Parse.libraryNames 4122638538261889776

MojoGrimoire.Parse.unmet 9043838935000611854

MojoGrimoire.Parse.TyEnv.mathCall 6352784591353263031

MojoGrimoire.Parse.divisorOfNone 15316396465839799412

MojoGrimoire.Parse.TyEnv.assertCall 7393234117476530364

MojoGrimoire.Parse.typedFunctions 9568448048458081072

MojoGrimoire.Parse.explicitFunction 7317007065909392659

MojoGrimoire.Parse.TyEnv.systemCall 11275664781200166810

MojoGrimoire.Parse.TyEnv.blockCall 13573580144111676039

MojoGrimoire.Parse.TyEnv.numbersCall 15168715735542127976

MojoGrimoire.Parse.TyEnv.shownTy 15216230314164801078
```
