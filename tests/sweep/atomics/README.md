# Feature: Atomic

A part of the feature *low-level library functions* (#1906) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). The
first part is [bits](../bits/README.md). It is about programs with one
thread. What two threads see is not covered.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that `Atomic[T]` is an ordinary struct with one field of type
`T`, whose methods read and write it. The probes confirmed it. Only the
comparison of floats was a surprise (point 4).

1. **The type.** `Atomic[T](v)` holds `v`, for any `T` that can be moved and
   destroyed. `T` can be left out (`infer`, `inferlit`), and `v` converts to
   `T` as a literal does (`i8_big`, `floatlit`); another type is
   `noMatchingInit` (`wrongtype`, `wrongstr`, `novalue`, `two`).
   - It moves and does not copy: `var b = a` is `implicitCopy`, also at the
     last use (`copy`, `copylast`, `move`), and `a.copy()` is `notCopyable`
     (`copym`). A struct with an `Atomic` field has no copy of its own either
     (`structcopy`, `copyfield`, `movefield`).
   - The value in it dies with it (`strT`, `del`, `delT`).
   - It has no `==`, `+`, `print`, `Bool` or `Int` (`eq`, `plus`, `print`,
     `boolconv`, `intconv`), no field that a program can name (`nomember2`),
     and no conversion from a number: `a = 3` is `typeMismatch` (`conv`,
     `assignval`, `fieldlit`).
   - It works as a field, an element, a part of a tuple, in an `Optional` and
     behind a pointer or an `ArcPointer`, as any such struct (`field`,
     `fieldptr`, `list`, `tup`, `opt`, `arc`, `ref`, `ptrto`).
2. **The operations** are those of a `T` that is a number. For another `T`,
   `Bool` and vectors included, each is `noMatchingMethod` (`bool`, `str`,
   `simd`).

   | Method | Does | Gives |
   | --- | --- | --- |
   | `a.load()` | | the value |
   | `a.store(v)` | sets it to `v` | nothing |
   | `a.fetch_add(v)`, `a.fetch_sub(v)` | adds, subtracts, and wraps as `T` does | the value **before** |
   | `a += v`, `a -= v` | the same | nothing |
   | `a.max(v)`, `a.min(v)` | keeps the greater, the lesser | nothing |
   | `a.compare_exchange(e, d)` | if the value is `e`, sets it to `d`; if not, sets `e` to the value | whether it was `e` |

   - All but `load` change `a`, which must be a place that can be changed:
     through a `read` parameter, on a temporary or in a method that only reads
     `self` they are `noMatchingMethod` (`imm`, `immadd`, `tmpadd`,
     `fieldread`), and `+=` is `immutablePlace` (`readself`, `reflistimm`).
     `load` works everywhere (`immload`, `tmpload`).
   - `e` is a place of type `T` that is changed, so a literal or an `Int` is
     `noMatchingMethod` (`cx_lit`, `cx_int`). It can be `d` too (`cx_same`).
3. **Arguments** convert to `T` as a literal does. Another type, a missing
   one, or an unknown keyword is `noMatchingMethod`, because each method has
   two forms (point 5) (`addwrong`, `addint`, `addstr`, `addnone`, `loadarg`,
   `kwbad`, `storebool`). For `+=`, which has one, it is `typeMismatch`
   (`iaddres`, `iaddint`). `*=` is `missingMethod` (`imul`). The keywords are
   `value`, `rhs`, `expected` and `desired` (`kwadd`, `cx_kw`).
   - A receiver and its arguments are evaluated in turn, and the argument is
     read before the value changes: `a.fetch_add(a.load())` doubles `a`
     (`order`, `ordargs`, `order_2`, `selfread`). An argument that raises
     changes nothing (`try`, `try2`).
4. **Floats.** `max` and `min` are those of the prelude: a NaN loses against a
   number, and of two equal numbers the argument stays, which shows for zeros
   (`nan`, `fz`). `compare_exchange` compares the **bits**: a NaN is equal to
   itself, and `0.0` is not `-0.0` (`fcmpx`).
5. **On a pointer.** `Atomic[T].load(p)`, `store`, `fetch_add`, `max`, `min`
   and `compare_exchange` do the same to the number behind a
   `Pointer[T, …]`, which need not be an `Atomic` (`st_basic`, `st_addr`,
   `st_int`). `fetch_sub` has no such form (`st_fetchsub`). Another type
   behind it, a value instead of a pointer, and a write through a read-only
   pointer are `noMatchingInit` (`st_wrongT`, `st_value`, `st_imm`).
   `Atomic.load(p)` takes the type from `p` (`st_noT`), and `Atomic[T].load(a)`
   is `a.load()` (`st_self`). An ordering in brackets stands after the name, as in
   point 6: `Atomic[T].load[ordering=Ordering.relaxed](p)` (`stord_*`).
6. **Orderings.** `ordering=` in brackets takes `Ordering.relaxed`,
   `acquire`, `release`, `acquire_release` or `sequential`
   (`ordering_2`, `ordrmw`, `ordvals`), also for a static form
   (`ord_ptr_ord`). It changes nothing for one thread.
   - The old names `RELAXED`, `ACQUIRE`, `RELEASE`, `ACQUIRE_RELEASE` and `SEQUENTIAL` still work, with a
     warning (`ordering_old_names`). The model lacks them (#2501).
   - `load` refuses `release` and `acquire_release`, and `store` refuses
     `acquire` and `acquire_release`, `violatedConstraint`, in a function that
     the program calls (`ordbad`, `ordbad2`, `loadrel`, `storeacqrel`,
     `ordunused`). The other operations take all five (`ord_fetch_add_*`).
   - The ordering is known at compile time: a member, `.x` alone, a constant
     or a parameter (`ord_const`, `ord_const_bad`, `ord_par`, `ord_par_bad`).
     A value of another type or a variable is `noMatchingMethod`
     (`ord_ordint`, `ord_ordstr`, `ord_ordvar`), and so is one without the
     keyword (`ordpos`). `.a if c else .b` has no type to look in,
     `caseWithoutType` (`ord_cond`).
   - `compare_exchange` takes `success_ordering`, `failure_ordering` and `weak`,
     a `Bool`, in any order and each alone (`ord_cx_one`, `ord_cx_swap`). With
     `ordering` or a `weak` of another type it is `noMatchingMethod`
     (`ord_cx_ord`, `ord_cx_weakname`). A comparison that fails may be
     `relaxed`, `acquire` or `sequential`, whatever the other ordering is.
   - `fence()` does nothing for one thread (`fence`, `fencerel`). It takes the
     ordering with its keyword or without (`ord_fence_kw`), and no argument in
     parentheses: `fence(3)` is `arityMismatch` (`ord_fence_arg`), and
     `fence[3]` is `typeMismatch` (`ord_fence_bad`).
   - An `Ordering` is a small value that copies. It has `==`, `!=` and a hash,
     prints as its name and has the `repr` `Ordering.x` (`ord_var2`,
     `ord_hash`, `ord_opt`, `ord_fmt`). No call makes one, `noMatchingInit`
     (`ord_ctor`, `ord_ctors`), it has no order, `missingMethod` (`ord_lt`),
     and no other member (`ord_val`, `ord_exists`).
7. **The type without its parameters.** `Atomic` alone is the type of what a
   variable or a parameter gets, if that is an `Atomic` (`noparam`,
   `ord_noT3`, `ord_noT4`), and `Atomic.m(p)` takes the type from its first
   argument (`ord_noT1`, `ord_noT2`). The value may be given as `value=`
   (`kw`, `ord_kwv2`), and by no other name (`ord_kwv`).
8. **`scope`** is a second parameter, a text that only its keyword gives
   (`scope`, `ord_scope4`). `""` is its default, and two values of different
   scopes have different types, `typeMismatch` (`ord_scope1` to
   `ord_scope3`).

## Predictions

A predictor written from points 2, 4 and 5 was right on 144 of 144 random
functions of nine operations each, in 14 number types, at `-O3` and `-O0`.
The probes `r_*` are 20 more of them.

## Not recorded

- **A likely compiler bug.** `a.compare_exchange[failure_ordering=.release]`,
  or `.acquire_release`, ends the compiler with a crash and no error. The
  record is
  [issue-1906.json](../../../docs/conformance/compiler-bugs/issue-1906.json).
- An `Atomic[Int256]` fails at the link, for lack of a library function.
- Errors with no class yet: `fence[Ordering.relaxed]()`, "'pop.fence' op can
  be given only acquire, release, acq_rel, and seq_cst orderings", and an
  `Atomic` made at compile time, "cannot materialize comptime value of type".
- `weak=True` may fail at any time; `cx_weak` holds only a comparison that
  must fail.
