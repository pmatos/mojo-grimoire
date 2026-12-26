# Members of the types of the library, used without a call

What the compiler says of `x.m` and `T.m`, where `m` is a member of a type of
the library, `x` a value and `T` the name of the type (#935, #982, #1036, #1423).
The list of members came from the language server of the pinned compiler and
from about 50,000 identifiers, each tried as `_ = T.m`.

A grid gives each of about seventy members, one that the type lacks among
them (`zzz`), thirteen uses each on the name of the type: read into `print`
(`*_print`), `_ =` (`*_discard`), a `var`, a `ref`, a statement, `^`
(`*_transferred`), a call (`*_called`), an assignment to a function,
`len = T.m` (`*_into_len`), and the targets of `=`, of `=` with an unknown
value (`*_assigned_unknown`), of `+=`, of `T.m.q = 1` (`*_field`) and of
`T.m[0] = 1` (`*_sub`). `sized_*` does so for a
trait. The other probes are `member_*`, the bounds of numbers on a variable;
`new_*` and `origin_*`, the origins and other names that the prelude has
beside those already known; `struct_flag_*`, the flags of a program's struct;
and `array_*` and `list_*`, members of these on a value.

Later probes, in `kept_*.cases.json`, follow the value that a member of a type gives:
`kept_*` a method that a variable, a list, a tuple or an argument holds; `open_*`,
`op_*`, `list_*`, `k_*` and `listm_*` the members of a generic type, with and without its
parameters; `num_*` and `len_*` those of a number; `dt_*` those of `DType`; `slen_*`
`String.__len__`; and `conv_*` the type `CallingConvention`.

## Rule

1. **Each member is one of six things**: a field, a constant, a type, a
   method, an overloaded method, or a constrained method, which exists only
   for some parameters of the type. What it is decides every use. A value of
   the type gives the constants and types too.
2. **On a value, a method that is not called is no value.** Every read is
   `unsupportedBoundMethod`; `ambiguousCall` when the method is overloaded,
   `violatedConstraint` when it is constrained, and `ambiguousStringLength`
   for `s.__len__` of a `String`. `print(x.m)` is `typeMismatch`, and `x.m^` is
   `transferFromElement`.
3. **Only a field can be assigned.** `=` and `op=` on any other member are
   `immutablePlace`, before an error in the value. `^` on a constant or a type
   is `transferFromConstant`.
4. **On the name of the type, a method is a value of a type of its own.** So
   `_ =` and `var` accept it, `print` is `notPrintable`, `ref` is
   `escapingReference`, a member of it is `unknownAttribute` and `^` is
   `transferFromElement`. The call `T.m()` is `arityMismatch`,
   `noMatchingInit` when the method is overloaded, and `missingMethod` on a
   constant. A field is `unknownVariable`. The value is copied implicitly, a list and a
   tuple hold it, and called with arguments it works on the first. Its subscript is
   `arityMismatch` where the method is named, `Int.copy[0]`, and `notAList` for a
   variable that keeps it. `String.__len__` is `ambiguousStringLength` in every use but
   an assignment to it.
5. **A generic type without its parameters** has its methods, but a constant
   or a type of it is `arityMismatch`, except the flags of `List`. A variable, a list or a
   tuple cannot keep its methods, which is `arityMismatch` too. With parameters, as in
   `List[Int].append`, all is as for any other type.
6. **Traits have no members**: every one is `unknownAttribute`.
7. **Origins are values too.** `_ =` and `var` accept one, `print` is
   `notPrintable`, a member is `unknownAttribute`, a call `missingMethod`.
8. **The three flags** `__unsafe_is_trivially_copyable`, `_movable` and
   `_deinitable`. Each is `True` for a number and a `Bool`. For `String`,
   `List` and `Error` only the second is. For a struct each is `True` when
   it is for every field and the struct does not declare the copy
   initializer, the move initializer or the `__deinit__` itself. A struct
   that is not `Copyable` lacks the first.

9. **`T.dtype`** of a type of numbers or vectors is a constant of `DType`.
   A constant of `DType` is no function (`missingMethod`) and no list (`notAList`).
10. **`CallingConvention`** is a type. The literals `"C"` and `"mojo"` convert to it, and nothing
    else does.

## What the model lacks

`behind.json` lists it: calls that give a method named on a type, or kept, the value to
work on (#934); `__len__` of a number and `Scalar.length` (#1813); an origin that a `var`
keeps (#1822); `CallingConvention.c` as a value, and any text that is not one of these literals, which is
accepted here (#1907); storage without values of an array (#2060); and a few uses of `DType`,
`String.__len__`, `Optional._value` and the niches of a list (#2052, #1820, #1596, #1903).
