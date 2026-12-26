# Dictionaries: keys by reference, makers and braces

More rules of the feature [dictionaries](README.md) (#1770), for sets and for structs made with
braces too. The number of a rule continues the README's.

## Rule

13. **A `ref` parameter takes a converted key only when the key is not in memory.** The key of
    `d[k]`, `pop(k)` and any `ref k: K` of a program's own method is such a parameter.
    - A literal converts, and so do an operator on numbers (`rk2c4`, `rk2c7`, `rk2c9`), a constant
      (`rk2d5`) and the result of a function that returns an `Int`, `one()`, `len(l)` or `Int(x)`
      (`rk2c6`, `rk2d3`, `rk2b6`).
    - In memory, and so `typeMismatch`, are a variable (`rk1a2`), an element (`rk2d2`), a `String`, the
      result of a function that raises (`rk2e7`), and one whose result has the type of a parameter
      in brackets: `abs(x)`, `l.pop()`, `o.or_else(4)`, or a generic function of the program (`rk1a4`,
      `rk4b2`, `rk2e9`, `rk2e1`).
    - A store `d[k] = v` finds a key that a getter gives before `v`, as the getter's `ref` is
      bound first (`rk3*`, `lr_*` in [struct-subscripts](../struct-subscripts/README.md)).
14. **`Dict[K, V](capacity=n)` is the one initializer with an argument** but for `copy=` and `move=`.
    `n` is an `Int` by keyword: `True`, `"a"`, a `UInt8` or a second argument is `noMatchingInit`. `Set`
    has none (`cm_*`). Without its types, `Dict(…)` is `noMatchingInit`, and `Dict[K]` too.
    An unknown name in the brackets is the first error, then one argument too many (`arityMismatch`), then
    a number for a type (`typeArgumentMismatch`), then one that is missing (`lt_*` in
    [type-arguments](../type-arguments/README.md)).
15. **`Dict[K, V].fromkeys(xs, v)` stores a copy of `v` for each element of `xs`.**
    - Both arguments are needed, by position or as `keys=` and `value=` (`ff_f02`, `ff_f14`,
      `bn_aa1`, `fi_i25`).
    - `xs` is a list, an array, a set, a dictionary, a range, an optional value or an iterator; a
      tuple and a text are not (`ff_f04` to `ff_f07`, `fi_i11`, `fi_i16`, `ff_f21`, `fi_i14`).
      `enumerate(l)` and `d.items()` fit a `K` that is their element's type only (`fi_i20`, `fk_9`,
      `fk_12`). An iterator in a variable is copied: it goes on where it was (`fk_3`).
    - An element must have the type `K` itself (`fi_i21`); `v` converts to `V` (`ff_f16`, `fi_i23`).
      `K` and `V` can be copied, or no call fits (`ff_f11`). Without the types in brackets the elements
      and `v` give them, whatever type is expected (`ff_f22`, `ff_f27`, `ff_f28`).
    - For each element: the key is copied from a place, moved out of any other value, and moved
      twice; then `v` is copied; then both move twice into the table (`fi_i01` to `fi_i10`).
16. **`d.keep_if(f)` takes out the pairs for which `f(k, v)` is `False`,** in the order of the
    dictionary, each at once (`ki_g05`, `ki_g06`). `f` may change the value (`ki_g13`) and
    capture variables (`ki_g04`), or be a `lambda` (`ki_g11`). One that may raise, or has other parameters or
    another result, is `typeMismatch` (`ki_g03`, `ki_g07`, `ki_g08`). A set has no such method (`ki_g15`).
17. **Braces beside an operator.** The right operand of an operator on a dictionary or a set takes the type
    of the left one, also in `|=`; a left one takes that of the right one in a comparison only
    (`bs_s01`, `bs_s02`, `bt_*`). Where the literal does not fit, it keeps its own type, and the
    operator is `typeMismatch`.
18. **Braces call an initializer** where a struct, a dictionary, an optional value or an `Error`
    is expected (`eb_*` in [typed-errors](../typed-errors/README.md)).
    - `{1, b = 2}` binds `b` by its name; a wrong name is `noMatchingInit` (`bs_*`). `{capacity = 3}` is an empty
      dictionary (`bn_aa4`). With no type expected, names in braces are `invalidType`.
    - For an `Optional[T]`, `{}` is the empty one and `{x}` holds `x`. `{1: 2}` and `{1}` for an
      optional dictionary or set are `noMatchingInit`: the braces do not make the value inside.
    - A struct without an initializer is `arityMismatch`, and one whose initializers do not fit
      `noMatchingInit` (`bu_*`).
19. **The values of a dictionary literal have one type.** `{1: [1.5], 2: [2]}` is fine, `{1: [1], 2: [2.5]}` is
    `violatedConstraint`, and values of different types are `noMatchingInit`. In a set `{[1], [2, 3]}` is
    `typeMismatch` (`bw_*`).
20. **`Set(xs)` of a list literal holds its elements, and of an array variable the array.** `Set("abc")` holds
    one text. `Set(range(4))` and `Set(d.keys())` are `noMatchingInit` (`bu_*`).

21. **Where a type is expected, braces take it from there** (`bg_*`, `bh_*`, `bi_*`, `bk_*`, `bo_*`, `oc_*`).
    - A tuple of as many elements, `{3, 4}` for a `Tuple[Int, Int]`, and `{}` with the default of each,
      which an array takes too (`bh_04`, `bh_08`, `bh_13`). An array has no other braces (`bh_10`).
    - A parameter of any convention: `ref e: S` takes `{1, 2}`, and a `mut` one no literal (`bg_01`, `bg_02`).
      A type parameter `T` takes the set or the dictionary (`bg_11`).
    - The other arm of a conditional, where nothing is expected of it: `S(1, 2) if c else {3, 4}`
      (`bg_23`, `bg_25`). What does not fit it is `noMatchingInit`, as in `2 if c else {1}`, since a literal
      has a type without initializers (`bg_28` to `bg_30`).
    - An argument with a default value may be left out, `{1}` for `S(a: Int, b: Int = 3)` (`bh_35`, `bh_37`).
    - An argument that does not fit is `typeMismatch` (`bh_01` to `bh_05`), but `noMatchingInit` for an
      `Optional`, which takes any value (`bh_24`). A dictionary for an `Optional` of another type is
      `typeMismatch` (`ob_int`, `bj_01`, `bj_05`).
      It is `noMatchingInit` too where the braces hold something and make a value that an `@implicit` initializer
      takes: the dictionary or the set that they are by themselves (`bi_01`, `bi_04`, `bi_08`), or a struct of the
      program or a tuple with so many values. One that takes a number, a `String` or any type counts for every
      `{1, 2}` (`bi_02`, `bi_11`). `{}` is none (`bi_03`, `bi_06`).
    - A dictionary literal for an `Error` by value has its own type, and becomes its text (`bg_18`).
    - For a type parameter with traits, `f[X: Sized](x: X)`, the braces are their own set or dictionary, if that
      has the traits. A set has `Sized`, `Boolable`, `Defaultable`, `Iterable`, `IterableOwned`, `Equatable`,
      `Comparable`, `Hashable`, `KeyElement`, `Copyable` and `Writable`, and is neither `Intable` nor
      `ImplicitlyCopyable` (`bo_1` to `bo_17`). Two arguments of one `X` must be of one type (`bo_two_mix`).
      Where `X` is given, as in a method of `B[X: K]`, the initializer that `K` asks for comes first (`bo_init_held`).
    - Among several functions, braces of values fit equally well a number, a vector, an `Error`, a
      `String`, a set and a struct with a fitting initializer, so two of these are ambiguous (`oc_ps`, `oc_pf`,
      `oc_pv`, `oc_pset`, `oc_pst`). A type parameter fits less well than these (`oc_i2`), and
      an `Optional` and a tuple less well still (`oc_go`, `oc_gt`, `oc_po`, `oc_pt`). Each value must fit the lane: `{a, a}` with a
      `UInt8` is no `Int`, and `{True, False}` no `Int` or `Bool` (`oc_iu`, `oc_ib`, `oc_bo`). A literal of a number fits
      any lane, though `{1.5, 2.5}` is then no `Int` (`oc_ifl`, `oc_v2x`). The number of lanes does not count (`oc_v4`).

22. **A set whose element type is open**, as in `def f(s: Set)`, has no operators, none of the methods that take
    another set and no hash, since these copy elements: `s == s`, `s <= s` and `s.issubset(s)` are
    `unprovenConstraint`, `hash(s)` is `typeMismatch` (`bj_06` to `bj_09`, `bj_11`). With the bounds
    `Copyable & KeyElement` they are allowed (`bj_12`, `bj_13`). The model asks for `Deinitable` too (#2051).

23. **Braces make every type of the library as its call does**: `{…}` where `T` is expected is `T(…)` with the
    same arguments, for `Deque`, `LinkedList`, `Counter`, `BinaryHeap`, `BitSet`, `StaticTuple`, `IndexList`,
    `OwnedPointer` and `ArcPointer` (`bk_*`; 96 programs written both ways end in the same way).
    - So `{}` is an empty collection, `{1, 2}` a deque of two elements, `{xs}` for a `Counter` counts the elements of
      the list `xs`, and `{7}` or `{fill = 7}` fills a static tuple.
    - What no initializer takes is `noMatchingInit` for a variable, a result or an element, and `typeMismatch`
      for an argument, as in rule 21. `{1: 2}` makes none of these types (`bk_cntdict`, `bk_deqdict`).
    - An element that is moved in, `{x^}`, is not copied (`bk_cexp2`, `bl_moves`).
24. **Beside an operator, braces are the argument of its method** (`bl_*`), so they take the type of the parameter:
    `c + {1}` is `c.__add__({1})`, where `{1}` is a `C`, or an `Int` if that is what `__add__` takes.
    - `x + {4}` is a sum of numbers, `s + {1}` adds the text `1`, `xs == {}` compares with an empty list.
    - On the left they are the argument of the reflected method: `{2} + c` is `c.__radd__({2})`, `{4} - x` is a
      difference of numbers, and `{1} == c` compares with `c`, as `<` and the others do.
    - A type without that method, as every collection, leaves the braces on the left their own type, a set or a
      dictionary: `{1, 2} | s` is a union of sets, and `{4, 5} + d` for a deque `d` is `missingMethod` (`bn_q_add`).
      `{}` has none there and is `invalidType`.
    - Braces that do not fit the parameter have their own type, and the operator rejects that with `typeMismatch`.
    - In `a == {3} == b` the braces are a set for both comparisons (`bl_chain2`), and `3 + {4}` for a literal `3` is the
      `Float64` 7 (`bl_lit_r`, `bn_lit_f`). The model has neither.

## Status

The model has these rules. Behind are: a vector with fewer values in braces than lanes (`oc_v4`, #1329); the error class of
`f({1, True})` among several functions (`oc_im`), and that of `p({1})` for a `ref` parameter of a struct with two fields
(`bg_03`); `fromkeys` with `_` for a type; `Dict.get(d, 1)` without types; `{copy = d}` and `{capacity = n}` for a list; the
error classes of some wrong calls of `keep_if`; `x.copy()` of a parameter `x: T` where `T` is `NoneType`; braces for an
`Optional[T]` of a generic function (`bg_12`); too many values for a static tuple (`bk_st_three_v`); and the class of a call that
is ambiguous because braces fit two functions (`bk_ovl`).
