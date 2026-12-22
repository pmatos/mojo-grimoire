# Name resolution: a type, function or module used as a value

The third part of the feature of [names](../names/README.md) (#1597): what
the compiler says when a name is found, but is not a variable. The folder
is a full grid, `NAME_USE`: each of seven names in each of thirty uses.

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

This rule explains the recorded result of every probe in the folder.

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
     fit. Where an `Int` is expected the message is another, with no class.
   - A type's name cannot be the value of a `var`: "dynamic type values not
     permitted yet", with no class.
3. **A function's name** is a value that a variable or a list can hold. In
   the other uses it behaves as a type's name.
4. **An overloaded function's name** must be settled first, so it is
   `ambiguousCall` in most uses. Where a type is expected the failed
   choice is `typeMismatch`.
5. **A module's name** behaves as a type's, except that a member it lacks
   and its use as a value of a `var` have messages of their own, with no
   class, and `[0]` is `notAList`.
6. **None can be set.** `N = 1` and `N += 1` are `immutablePlace` for all
   seven.

The model step can follow the grid; no single class covers "not a value".

## Errors with no class yet

| Error | The compiler's message | Probe |
| --- | --- | --- |
| a type or trait as the value of a `var` | dynamic type values not permitted yet; try creating a 'comptime' instead of a 'var' | `Int_var` |
| `Int` where an `Int` is expected | cannot implicitly convert 'Int' type as a value to an instance of 'Int'; did you mean to instantiate 'Int'? | `Int_varT` |
| `[0]` on a struct's name | 'Bx' has no free parameters; remove the extra binding | `Bx_sub` |
| `[0]` on a trait's name | types are not subscriptable | `Tr_sub` |
| `^` after a type's or module's name | cannot transfer from a parameter expression; did you want to introduce a local 'var'? | `Int_xfer` |
| an overloaded function as an argument or index | invalid call to 'h': cannot convert function to non-function type 'Int' | `fnover_arg` |
| a module as the value of a `var` | cannot use package name 'mm' as a runtime value | `mod_var` |
| a member that a module lacks | package 'math' has no declaration 'q' | `mod_attr` |

The second and the sixth are type mismatches and read as `typeMismatch`.

## Status

Of the 210 probes here the model agrees with 55. The others are in this
folder's `behind.json`. It reads 58 of them, and mostly calls the name
unknown.
