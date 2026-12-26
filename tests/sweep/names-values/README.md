# Name resolution: a type, function or module used as a value

The third part of the feature of [names](../names/README.md) (#1597): what
the compiler says when a name is found, but is not a variable. The folder
has a full grid, `NAME_USE`: each of seven names in each of thirty uses. The
other probes were made for the model (`docs/decisions/semantics-names.md`):
`value_*` for what the grid leaves out, `need_*` for which error comes first
when a type's name is used, `more_*` for the causes that random programs
showed, `generic_*` for functions and `bound_*` for types given to a generic function,
`type_*` for generic types with and without their parameters (`list`, `list_int`,
`simd_two`, a struct `gen`) and a trait of the prelude in 23 uses, `overloaded_*` for the
name of several functions as an operand, an index or an element, `function_*` for
functions given to generic ones, `instance_*` for a generic function with its type
arguments as a value,
`merged_*` for functions in a list or a conditional, `several_*` for several names set
at once, `typed_*` for the parts of a list with a type, `member_*` for members of functions,
`library_*` and `single_*` for functions of the library, and
`value_random_*`, forty programs of a generator that uses such names in one or
two statements beside structs with random methods.

The names are `Int`, a struct `Bx`, a trait `Tr`, a constant `KT` that
holds `Int` (`ctype`), a function (`fn`), a function with two overloads
(`fnover`) and an imported module (`mod`). The uses are printing it, an
index of an `Int`, a list and a `range` (`idxInt`, `idxLst`, `idxRng`), an
operand (`add`, `addL`, `eq`, `neg`, `not`), a condition (`if`), an argument
(`arg`), the value of a variable without and with a type (`var`, `varT`), an
assigned value (`asg`), an element (`elem`, `elemT`), `_ =` (`disc`), a
statement (`stmt`), the object of a member, a method call, a subscript and a
call (`attr`, `call0`, `sub`, `call`), `ref`, `^` (`xfer`), `for`, `raise`,
and the target of `=`, `+=`, `[0] =` and `.q =` (`asgto`, `augto`, `subto`,
`attrto`).

## Rule

This rule explains the recorded result of every probe of the grid.

1. **The name is found first, by the scopes of
   [names](../names/README.md), and is then a value of a type of its own.**
   A type's name has the type of types, a function's its function type, a
   module's a module type. The use is then checked like the same use of a
   variable whose type has no such operation. So a bare name, or `_ =` it,
   is accepted.
2. **A type's name** therefore gives `notPrintable` in `print`,
   `noMatchingMethod` as the right operand or as the index of a list,
   `missingMethod` as an operand on the left, a condition or what a `for`
   goes over, `noMatchingInit` as the first element of a list,
   `unknownAttribute` for a member it lacks, `escapingReference` for `ref`,
   and `typeMismatch` where a value of another type is expected, which
   includes the index of an `Int` or a `range` (#1514). A trait's name
   behaves as a struct's, but calling it is `noMatchingInit`.
   - `Int`, and a constant that holds it, differ in two places. As an
     operand on the left or a condition they are `typeMismatch` and not
     `missingMethod`, since `Int` has the method and only its `self` does not
     fit. This is so for every type that has the operator's method, such as a
     struct with an `__add__`. For the equality of a `String`, which has
     several overloads, it is `noMatchingMethod`.
   - `T == U` and `T != U` on the names of two types compare the types
     themselves, whatever methods they have. Traits and modules have no such
     comparison.
   - `T.copy()` is `arityMismatch` when `T` has a `copy`, and `T[0]` is
     `arityMismatch` when `T` takes no parameters.
   - A type's name cannot be the value of a `var`: `typeAsValue`.
   - A generic type with its parameters, `List[Int]`, is a type like any other. `for`
     over one of the library that has `__iter__` is `noMatchingMethod`, and a further
     subscript `arityMismatch`. Without its parameters, `List`, it is a value too,
     but with an incomplete type: `==` is `invalidType`, a tuple of it, a t-string and an
     argument of a generic function are `typeAsValue`, and `print([List])` is
     `notPrintable`, where `print([Int])` is `typeMismatch`.
   - As a manager of `with`, any type's name is `typeAsValue`.
   - `T.m(…)` counts its arguments, with the receiver, before it looks at their types:
     `String.upper(1, 2)` is `arityMismatch`, and `String.upper(1)` `typeMismatch` (`tc_*`).
   - `FloatLiteral` has the constants `infinity`, `negative_infinity`, `nan` and
     `negative_zero`, which no literal writes and which become a number of any
     floating-point type. `IntLiteral` has none (`fl_*`).
   - It meets no bound of a type parameter, not even `AnyType`, so giving it to a
     generic function is `typeMismatch` (`bound_*`). A module's name is the same, but
     `None` and a function's name are values that meet `AnyType`.
   - Naming a struct needs its traits only. An operator, a condition, a `for`, a
     subscript and a member need what the struct holds and the method that they
     look up, so an error there comes before the one of the use.
3. **A function's name** is a value that a variable or a list can hold. In
   the other uses it behaves as a type's name.
   - Given to a generic function, it binds the type parameter to its function type,
     and so does a variable that holds a function. Of the traits of the library a
     function type has `Copyable`, `Movable`, `ImplicitlyCopyable`, `Deinitable`,
     `RegisterPassable` and `TrivialRegisterPassable`; any other bound is
     `typeMismatch`. `None` has the same ones, but a type parameter written as
     `NoneType` has `Writable` and `Defaultable` too. In the instance `x.copy()` is
     the function itself, although `f.copy()` elsewhere is `unknownAttribute`.
   - A generic function is a value once its type arguments are written: `ident[Int]`
     is a function of the type of that instance, wherever a function may stand. Wrong
     type arguments are the errors that they are in a call. Its name alone is
     accepted only by `_ =`; a variable, a list and a type parameter that would hold
     it are `arityMismatch`, and where a function type is expected it is
     `typeMismatch`. So it is in `print(gen)`, `[gen]` and `gen[]`, while
     `gen == gen` is `missingMethod`, `gen.copy()` and `gen.x` are `unknownAttribute`, and an argument of a call is an
     error before the call's own (`unbound*`). A slice in the brackets, `gen[0:1]`, is
     `typeMismatch` where the parameter is no `Slice` (`slices1_*`).
   - A method with parameters is a function after its type and all its brackets,
     `A.times[4]`, and the first of several methods that takes the brackets is meant. With no
     brackets or too few it is `arityMismatch`, `ambiguousCall` when several have the
     name. After a value, `a.times[4]` is `unsupportedBoundMethod` (`methods1_*`).
   - A method of a value that is not called, `x.m` or `x.m[2]`, is `unsupportedBoundMethod` as the value
     of a variable or in a list, `typeMismatch` as an argument, `noMatchingMethod` in `1 + x.m`,
     `transferFromElement` in `x.m^` and `immutablePlace` as a target, before the errors of the value. It is so in
     a struct with parameters too, whose instance may hold no such method yet (`methods2_*` to `methods7_*`).
   - `comptime F = f` is a function too. Of a name that is declared several times it is
     `ambiguousCall`, and for a constant that is a number, a truth value or a text any
     function is `typeMismatch` (`constants1_*`).
   - Two functions have a common type in a conditional, or as the first two elements of a
     list, only when their types are the same, with the same parameter names. An instance
     `ident[Int]` beside another function has none. Both are `typeMismatch` (`merged_a*`).
     Once the first two agree, a third of another name fits (`merged_list_*`). A variable named like a
     generic function hides it, also before brackets (`merged_b*`).
   - A function of the library that is declared once is a value like one of the
     program (`chr`, `ascii`, `atol`, `atof` and `input`: `lv_*`), and so is `abs[Int]`; one that is
     declared several times is an overloaded name (point 4). Given for a type parameter, some of these are
     accepted (`bin`, `hex`, `oct`, `repr`, `debug_assert`), and others are generic functions there,
     `arityMismatch` (`lu_*`), which the model does not tell apart.
   - A name of the prelude is hidden by a declaration, a variable or a parameter of the program like
     any other name (`lw_*`).
   - Brackets after a method that has no parameters are `arityMismatch`, as they are after
     a function, and empty ones say no more than none: `x.f[]()` is `x.f()` (`mb_*`).
4. **An overloaded function's name** must be settled first. Where a function
   type is expected, the overload whose type converts to it is chosen. A failed
   choice is `typeMismatch` where one type is expected: the operand of a number
   (`n - ko`) or of a struct with one such method, the index of a dictionary, a struct
   or a number, and an arm of a conditional. It is `noMatchingMethod` where none of several
   methods of a struct takes it, `noMatchingInit` as an element of a tuple, and `ambiguousCall`
   in the other uses, such as `1 + ko`, `n ** ko`, the index of a list and the
   argument for a type parameter. In `n += ko` and `b &= ko` it is `typeMismatch`, in
   `t += ko` for a text `ambiguousCall`, and where the type lacks the method of the
   operator that is the error, `missingMethod`. An
   overloaded name of the prelude, `len`, behaves in the same way.
   - Where a function of the name has parameters in brackets, `1 + g` and `1 + f` are `noMatchingMethod`,
     whether it is the only one or one of several, since a literal has several methods and none takes it. So
     are `n ** g` and `t == g` for a text. Where there is one method, as in `n + g`, it is `typeMismatch`.
     On the left, `g + 1` is `missingMethod` for a single function and `ambiguousCall` for several (`oo_*`).
   Several names set at once, `f, x = 1, 2`, read the values first, and then each fixed
   name is `immutablePlace` (`target_*`). `x, len = 1, 2` is `noMatchingInit`, since the value does not
   convert to an overloaded function of the library (`lt_*`). What is wrong with a call among the names comes
   before both: `abs, h(nada) = 1, 2` is `unknownVariable` (`target_c*`).
5. **A module's name** behaves as a type's, except that a member it lacks
   has a message of its own, with no class, and `[0]` is `notAList`.
6. **A number type has `dtype`**, a constant of the type `DType` (`dt_*`): `UInt8.dtype` is
   `DType.uint8` and `Int.dtype` is `DType.int`, which is not `DType.int64`. `Bool` has none.
   In a `match`, `Bool.MAX` names a case, which `Bool` lacks: `unknownAttribute`; `Int.MAX` is
   a value (`bm_*`). Brackets after a name with no parameters are `arityMismatch`, also when
   they name one, `E[at=1]` (`bk_*`).
7. **None can be set.** `N = 1` and `N += 1` are `immutablePlace` for all
   seven.

## Errors with no class yet

| Error | The compiler's message | Probe |
| --- | --- | --- |
| a member that a module lacks | package 'math' has no declaration 'q' | `mod_attr` |
| an assignment to a name that is not declared | implicit declaration of 'a' is not allowed; add 'var' to declare a new name | `value_a21` |

## Status

Steps 1 to 5 of the loop are done. Of the 1,776 probes here the model agrees with
1,726, all 210 of the grid among them. The others wait for another feature, whose
issue is beside each in this folder's `behind.json`: a function or method of the
library used as a value (`lu_*`, `constants1_*`), a member of a library type with its
parameters (`type_list_gen`, `type_simd_two_sub`), and forms that the model does not read yet.
