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
name of several functions as an operand, an index or an element, and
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
   - It meets no bound of a type parameter, not even `AnyType`, so giving it to a
     generic function is `typeMismatch` (`bound_*`). A module's name is the same, but
     `None` and a function's name are values that meet `AnyType`.
   - Naming a struct needs its traits only. An operator, a condition, a `for`, a
     subscript and a member need what the struct holds and the method that they
     look up, so an error there comes before the one of the use.
3. **A function's name** is a value that a variable or a list can hold. In
   the other uses it behaves as a type's name.
4. **An overloaded function's name** must be settled first. Where a function
   type is expected, the overload whose type converts to it is chosen. A failed
   choice is `typeMismatch` where one type is expected: the operand of a number
   (`n - ko`) or of a struct with one such method, the index of a dictionary, a struct
   or a number, and an arm of a conditional. It is `noMatchingMethod` where none of several
   methods of a struct takes it, `noMatchingInit` as an element of a tuple, and `ambiguousCall`
   in the other uses, such as `1 + ko`, `n ** ko` and the index of a list. An
   overloaded name of the prelude, `len`, behaves in the same way.
5. **A module's name** behaves as a type's, except that a member it lacks
   has a message of its own, with no class, and `[0]` is `notAList`.
6. **None can be set.** `N = 1` and `N += 1` are `immutablePlace` for all
   seven.

## Errors with no class yet

| Error | The compiler's message | Probe |
| --- | --- | --- |
| a member that a module lacks | package 'math' has no declaration 'q' | `mod_attr` |
| an assignment to a name that is not declared | implicit declaration of 'a' is not allowed; add 'var' to declare a new name | `value_a21` |

## Status

Of the 735 probes here the model agrees with 692, all 210 of the grid among them.
The rest are in this folder's `behind.json`. They are, by cause:

- a generic function (`generic_*`), a function (`bound_fn`) or `None` (`bound_none`)
  given to a generic function;
- an overloaded function beside `max` or `abs`, in `+=`, as the operand of a struct
  whose method takes a function, after `raise`, in a constant or in a list
  (`overloaded_*`);
- a member of a type with its parameters (`type_list_int_*`, `type_simd_two_*`), and
  the name of a generic type of the program in `with` (`type_gen_with`);
- a value that a type of the library has as a member, such as
  `AddressSpace.GENERIC` or `FloatLiteral.infinity`;
- a type as the value that a `match` looks at (`match_on_type_*`);
- a parameter of the type `SIMDLength` as a constant of another type
  (`lanes_as_bool`);
- forms that the model does not read yet, such as a trait on one line and `del`.
