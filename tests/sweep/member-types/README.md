# Feature: members with no type before them

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). `.c`
is the member `c` of the type that is expected where it stands: a case, a constant
of the program's own struct, `Int.MAX`. [match-patterns](../match-patterns/README.md)
holds the first probes on it. These ask in which places a type is expected.

## Rule

1. **Default values and constants** expect their declared type, inside a tuple, a
   list, a conditional and the arguments of a call too (`ma_*`, `mb_*`). With no
   declared type, `comptime x = .MAX` is `caseWithoutType` (`mb_5`). A default is
   checked although no call uses it (`ma_u*`).
   In a declaration with a type parameter `T`, `.c` is a member of the bound of `T`, and
   the declaration is checked once: `m: T = .MAX` is `unknownAttribute` unless a trait
   has it, and `n: Int = .N` is `typeMismatch` if `N` is no `Int` (`dm_*`, `dn_*`).
2. **`comptime if` and `comptime match`** expect the type of the other side or of the
   constant, as the statements that run do (`mc_*`, `md_*`).
3. **`q + .c` is `q.__add__(.c)`.** The type expected of `.c` is that of the
   parameter of the method, which need not be the type of `q` (`na_30`, `oa_7`,
   `oa_11`). With no such method the error is `missingMethod`, although `q` may stand
   on the right of the operator, and with several it is `ambiguousCall`, whatever
   `c` is (`oa_13`, `oa_37`, `oa_45`). `q += .c` asks `__iadd__` in the same way
   (`oa_97` to `oa_101`).
4. **`.c + q` is `q.__radd__(.c)`**, also where the type that `.c` gets has an `__add__`
   for `q` (`oa_30`). With no such method or several, `.c` has no type:
   `caseWithoutType` (`oa_2`, `oa_50`). A comparison is turned around: `.c > q`
   is `q.__lt__(.c)` (`oa_54` to `oa_62`).
5. **`and` and `or`** expect nothing (`oa_89`, `oa_90`), and `s * .c` for a text
   expects an `Int` (`oa_86`).
6. **Overloads are chosen without it.** `.c` fits each parameter equally well, whether
   or not its type has such a member. So `f(1, .MAX)` is decided by `1`, and `f(.MAX)`
   is `ambiguousCall` (`na_19` to `na_21`, `na_36`).
7. **A type parameter** is found from the other arguments, and then expected: `max(1, .MAX)`,
   `g(E.a, .b)`, and `g(1, [.MAX])` for a `List[T]` (`na_7` to `na_15`, `na_34`,
   `na_35`). With no other argument it can't be found (`me_12`).
8. **As a pattern of a type with cases**, an `enum` or `Bool`, `.c` is only a case. Another
   member is `unknownAttribute`, with the type before it too (`md_13`, `qa_*`).

9. **Where no type can be found**, what is wrong around `.c` comes first (`oa_85` to `oa_107`, and
   `untyped*` in [expected-names](../expected-names/README.md)). An operator that the type on the left lacks is
   `missingMethod`, and one of several methods, as that of a literal, `noMatchingMethod`. A function of the library that is
   declared several times is `noMatchingInit`, one declared once `arityMismatch`, and `String(.c)`, `Bool(.c)` and
   `repr(.c)` look `c` up in one of their types: `unknownAttribute`. `raise .c` expects an `Error`, and
   nothing in a `try`, where it is `caseWithoutType` (`open*` in [typed-errors](../typed-errors/README.md)).

`Bool.MAX` is `True` and `Bool.MIN` is `False` (`na_2`, `pa_*`).

## Where the model is behind

- `.MAX.MIN`, a member of such a member, and `.c()` where the member is no call
  (`mb_17`, `na_18`).
- `.c + q` where both `q` and the type of `.c` have a method for it (`oa_30`).
- Calls of library functions that no argument decides, and operators that a list or
  text does not have: another error is found first (`me_27`).
