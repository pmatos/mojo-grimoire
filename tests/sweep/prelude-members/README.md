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
   constant. A field is `unknownVariable`.
5. **A generic type without its parameters** has its methods, but a constant
   or a type of it is `arityMismatch`.
6. **Traits have no members**: every one is `unknownAttribute`.
7. **Origins are values too.** `_ =` and `var` accept one, `print` is
   `notPrintable`, a member is `unknownAttribute`, a call `missingMethod`.
8. **The three flags** `__unsafe_is_trivially_copyable`, `_movable` and
   `_deinitable`. Each is `True` for a number and a `Bool`. For `String`,
   `List` and `Error` only the second is. For a struct each is `True` when
   it is for every field and the struct does not declare the copy
   initializer, the move initializer or the `__deinit__` itself. A struct
   that is not `Copyable` lacks the first.

## What the model lacks

`behind.json` lists it: `List.m` on the bare name of the generic type, which
is read as a syntax error; a method or an origin that a `var` keeps; members of
the constants of `DType`; and `CallingConvention` as a type (#1597, #1822, #2060, #975).
