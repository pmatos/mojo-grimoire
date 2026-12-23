# The probe sweep

The probe programs of #96, with the pinned compiler's result of each,
which `scripts/sweep.py` runs against two builds of the model
([conformance.md](../../docs/decisions/conformance.md#the-probe-sweep)).
Each `GROUP/NAME.mojo` has its result in `GROUP/NAME.json`, recorded
with `scripts/conformance.py record --mojo WRAPPER` from the nightly
1.4.0.dev2026121305.

- `pairs/`: the matrix of the ruling of 2026-11-20 on #96. Each program
  holds two errors of different classes, in either order of the text, in
  one function, in two functions or at the top level.
- `pairs2/`: the matrix's pairs with an escaping reference or a missing
  return, an error of a declaration, beside each other class.
- `nested/`: one error inside the construct of another, such as an
  argument of a call that does not fit.
- `siblings/`: two errors in two arguments of one call.
- `singles/`: each class of the matrix alone.
- `p96/`: the probes of #96's plan, named as in its section 1.
- `samecall/`, `samecall2/`, `icprobe/`, `icprobe2/`, `instprobe/`,
  `instprobe2/`, `mrprobe/`, `dlprobe/` and `extras/`: the ruling's
  probes of two errors in one call, of implicit copies, of instantiation
  errors, of missing returns and of declarations.
- `order6/`: Part 6's probes of the type phase's order whose compiler
  diagnostic had no class when they were recorded (#319). The shape
  messages of `main` still have none, by design
  ([the entry point](../../docs/decisions/conformance-classes-main.md)),
  so the suite cannot hold the five programs that record them;
  those whose unknown type the model classes `invalidType` have agreed
  since #237. `type_review_p10`, two functions of one signature, has had
  the class `duplicate` since the ruling of 2026-12-02 on #319, as have
  the 31 `pairs/` and `singles/` programs of that message; all 32 agree
  since #454 taught the runner to read a rejection with no location. The
  89 programs of "invalid redefinition of 'V'", in `order6/`, `pairs/`,
  `pairs2/`, `dlprobe/` and `singles/`, were re-recorded with
  `duplicate` by #319, and agree. `p96/g3` and the programs of
  `nomain/`, with no `main`, moved to the suite's `rejected/no_main_*`
  once a pattern that writes out `'main'` needed no name slot (#868).
- `order7/`: Part 7's and Part 8's probes of the instantiation phase's order whose
  result differs at `-O0`, an order left undefined (#331), and so are
  unrecorded; or that the model rejects for another reason: a struct's
  `__bool__` in a condition (#195) and the destructor of a struct never
  used (#264). `inst_range_*` are #339's probes of the arguments of
  `range` whose first error differs between the levels: the model follows
  `-O3`, which puts the array index before the literal and before the
  list index, whichever of the two is written first.
- `order9/`: Part 9's probes of the order inside a call that the model
  rejects for another reason: an element of an `Int` passed `mut`
  (#222), and an unknown function, which the compiler calls an unknown
  declaration. `call_c19`, `call_d05` and `call_d15`, a temporary passed
  `mut`, have agreed since the model reported it as `immutablePlace`, as
  the compiler does (#81).
- `order11/`: Part 11's probes of the order inside declarations.
  `decl_cmp_c1` and `decl_cmp_c3`, comparisons with a literal operand
  that holds a place that cannot be copied implicitly, have agreed since
  the model ordered such a literal by its conversion (#338). `decl_empty_*` are empty literals that the
  compiler reports with a message that has no class yet (#128). The
  unknown type name agrees since #237: `decl_i10`, which the model
  reported as the duplicated name, and `decl_i11`. `decl_review_*` are
  the review's probes of #340 that the model gets wrong for another
  reason: a struct's subscript as a `ref` target (#198) and an empty
  literal (#128). `decl_review_r33`, a literal passed to `len`, has
  agreed since #341.
- `order12/`: the review's probes of #342 (Part 4c of #96) that only the
  removed bridges gave the compiler's class: a comparison whose literal
  operand holds a place that cannot be copied implicitly, after another
  argument of the statement (#338). Each comparison alone was wrong
  before and after #342, and #323 lists them; all eight have agreed
  since #338 ordered such a literal by its conversion.
- `cmp338/`: #338's probes of a comparison whose literal operand holds
  a place that cannot be copied implicitly: the one-statement
  regressions of #96's stack that #338 fixes (`one_statement`,
  `nested_array`), and the shapes its conversion orders
  (`right_unconforming`, `right_bool_conversion` and `left_int`, a
  literal of two elements beside an `Int`).
- `main852/`: #852's probes of a later free function of an earlier one's
  name, a second `main` included, whose first error has no class: a
  shape message of `main`, which has none by design
  ([the entry point](../../docs/decisions/conformance-classes-main.md)),
  or, in `deinit_param` and `redef_deinit_param`, a `deinit` parameter of
  a free function: the later function is checked where the first of its
  name stands, after its body and before every later declaration. The
  probes whose first error has a class are in the suite's
  `order/type_852_*`.
- `corpus/`: random programs of #260's review whose class Part 4 or Part
  11 of #96 changed, each listed on its PR with the open issue of its rejection,
  named `GROUP_NAME` after their place in that corpus.
- `literal/` records the lifetime of a place read directly and again by
  a late getter in the same literal: it dies before the getter (#1131).
- `loopexit/`: #276's probes of a `break` outside any loop in code that a
  constant test makes dead, and of a `while True:` that ends only at a
  `break`. The compiler checks neither as reachable code, at every
  optimization level; the model tests no constant, so each disagrees
  until #346 is ruled.
- `iterable/`: a nested literal passed to `List[T]` reads a place before
  a sibling literal transfers it (#308), a control for the late reads
  of #759.
- `generated/`: the generated programs of #1427 on which the model was
  wrong when they were recorded, stored as the suite's
  [`generated/`](../conformance/README.md#programs-that-share-their-setup).
  When one agrees, its line moves to a cases file of the suite. `run_sweep_*`
  are valid programs: an operator beside a one-element literal reads its
  operands in another order (#1429). The `error_*` programs report
  another error first (#1429).
- `operand-order/`: the probes of the first feature taken through the rule
  loop (#1582), the order of an operation's operands. Its README states
  the rule that explains them.
- `chains/`, `loop-else/` and `small-forms/`: the probes of #1819, chained
  comparisons with `is`; `else` on loops and places as loop targets; and
  types without their parameters, decorators, docstrings, `assert` and
  `x := e`. Each README states a part of the rule that explains them, and
  each `behind.json` lists the probes on which the model is behind.
- `destruction/`: the probes of the feature of #1592, when a value is
  destroyed, with the examples of the single-program issues closed into it
  on 2026-12-17. Its README states the rule that explains them.
- `raising/`: the probes of the feature of #1593, raising as a path out,
  with the examples of the single-program issues closed into it on
  2026-12-17. Its README states the rule that explains them, and its own
  `behind.json` lists the probes on which the model is behind.
- `finally/`: the probes of #1460, a part of the same feature: a `return`,
  a `break` or a `continue` that leaves through a `finally`. Its README
  states the rule that explains them, and its own `behind.json` lists the
  probes on which the model is behind.
- `transfers/`: the feature of #1594, with the examples of the single-program
  issues closed into it on 2026-12-17.
- `error-order/`: the feature of #1595, with the examples of the single-program
  issues closed into it on 2026-12-17.
- `error-classes/`: the feature of #1596, with the examples of the single-program
  issues closed into it on 2026-12-17.
- `match/`, `match-owned/`, `match-patterns/` and `enums/`: the probes of
  #1810, pattern matching. The README of `match/` states what a match does,
  whose probes with a value that it takes apart are in `match-owned/`, that
  of `match-patterns/` the statements, the patterns and coverage, and that
  of `enums/` the types with cases, `enum` and `union`. Each `behind.json`
  lists the probes on which the model is behind.
- `traits/`: the probes of the feature of #1333, trait declarations,
  conformance and generic functions with trait bounds. Its README states
  the rule that explains them, and its own `behind.json` lists the probes
  on which the model is behind.
- `tuples/` and `optional/`: the probes of #1332, tuples and `Optional`
  values. Each README states the rule that explains them, and each
  `behind.json` lists the probes on which the model is behind.
- `ternary/` and `ternary-types/`: the probes of #1753, conditional
  expressions, the second holding most of those on the type of the result.
  The README of `ternary/` states the rule that explains them, and each
  `behind.json` lists the probes on which the model is behind.
- `implicit/`: the probes of #1753 on the decorator `@implicit` and the
  conversions that it allows. Its README states the rule that explains them,
  and its own `behind.json` lists the probes on which the model is behind.
- `closures/` and `closures-types/`: the probes of #937, closures and
  nested functions, the second holding those on their forms, names and
  types. The README of `closures/` states the rule that explains them, and
  each `behind.json` lists the probes on which the model is behind.
- `comptime/`, `comptime-params/`, `comptime-if/` and `generic-structs/`: the
  probes of #1814, compile-time code: constants, value parameters and
  `where`, `comptime if`, `for` and `assert`, and structs with parameters.
  The README of `comptime/` states the rule first and the others continue
  it, and each `behind.json` lists the probes on which the model is behind.
- `dict/`, `set/` and `in-operator/`: the probes of #1770, dictionaries,
  sets and the operators `in` and `not in`. Each README states a part of
  the rule that explains them, and each `behind.json` lists the probes on
  which the model is behind.
- `names/`, `names-order/` and `names-values/`: the probes of the feature of
  #1597, name resolution, with the examples of the single-program issues
  closed into it on 2026-12-17: scopes and lookup, the order in which
  declarations are checked, and a type, function or module used as a value.
  Each README states a part of the rule that explains them, and each
  `behind.json` lists the probes on which the model is behind.
- `literal-types/`: the feature of #1598, the type a literal takes, with
  the examples of the single-program issues closed into it on 2026-12-17.
  Its README states the rule that explains them, and its own `behind.json`
  lists the probes on which the model is behind.
- `functions/`, `sort/`, `math/` and `asserts/`: the probes of #1824,
  library functions that are not about text. Each README states a part of
  the rule that explains them, starting with `functions/`, and each
  `behind.json` lists the probes on which the model is behind.
- `iterators/`: the probes of #1825, `enumerate`, `zip`, `reversed`, `map`,
  `filter`, `iter` and `next`. Its README states the rule that explains
  them, that of choosing an overload included, and its own `behind.json`
  lists the probes on which the model is behind.
- `comprehensions/`: the probes of #1826, comprehensions of lists, sets and
  dictionaries. Its README states the rule that explains them, and its own
  `behind.json` lists the probes on which the model is behind.
- `integers/`: the probes of #1331, the fixed-width integers and their
  scalar SIMD spellings. Its README states the rule that explains them, and
  its own `behind.json` lists the probes on which the model is behind.
- `simd/`: the probes of #1813, vectors of more than one lane
  (`SIMD[DType.t, n]`). Its README states the rule that explains them, and
  its own `behind.json` lists the probes on which the model is behind.
- `floats/`: the probes of #1028, float literals and the floating-point
  types. Its README states the rule that explains them, and its own
  `behind.json` lists the probes on which the model is behind.
- `with/` and `input/`: the probes of #1821, the `with` statement, and how
  a program reads files, standard input and its arguments. Each README
  states a part of the rule that explains them, and each `behind.json`
  lists the probes on which the model is behind. Many programs of `input/`
  have [an input](../conformance/README.md#programs-that-need-an-input).
- `c-calls/` and `c-functions/`: the probes of #1907, calls of C functions
  with `external_call`, functions with `abi("C")`, and what each C function
  that Lojok calls does. Each README states a part of the rule that explains
  them, and each `behind.json` lists the probes on which the model is
  behind. The probes with no recorded result wait for an error class of
  their own.
- `keywords/`: the probes of #1740, keyword arguments. Its README states
  the rule that explains them, and its own `behind.json` lists the probes
  on which the model is behind.
- `defaults/`: the probes of #1689, default values of parameters. Its README
  states the rule that explains them, and its own `behind.json` lists the
  probes on which the model is behind.
- `variadics/` and `variadic-overloads/`: the probes of #1917, `*args`,
  packs and `**kwargs`, and how a call chooses between overloads, variadic
  or not. Each README states the rule that explains them, and each
  `behind.json` lists the probes on which the model is behind.
- `typed-errors/`: the probes of #1918, `raises MyError` and `except MyError
  as e`. Its README states the rule that explains them, and its own
  `behind.json` lists the probes on which the model is behind.
- `pointers/`, `origins/` and `allocations/`: the probes of #1822, pointers
  and origins: `Pointer` as a place and a value; the origins in its type and
  in signatures, and what converts; and pointers from an address, `alloc`,
  `OwnedPointer` and `ArcPointer`. Each README states its part of the rule,
  starting with that of `pointers/`, and each `behind.json` lists the probes
  on which the model is behind.
- `layout/`: the probes of #1903, how many bytes each type takes, where its
  parts are, which addresses stay, and values read through a pointer of
  another type. `lifetimes/`: a part of the feature of #1592, what a call
  that never returns, such as `exit`, does to the deaths around it, and when
  numbers, lists and texts end. Each README states the rule that explains
  them, and each `behind.json` lists the probes on which the model is behind.
- `members-places/`: the probes of the feature of #1599, members of values
  that are not places, parts of a struct's subscript, members named on the
  struct and `out` parameters, with the examples of the single-program
  issues closed into it on 2026-12-17. Its README states the rule that
  explains them, and its own `behind.json` lists the probes on which the
  model is behind.
- `struct-subscripts/`: the probes of the same feature about a struct with
  `__getitem__` and `__setitem__`, with a `behind.json` of their own.
- `bits/`, `atomics/` and `system/`: the probes of #1906, low-level
  functions of the library: those of `std.bit`, `Atomic`, the environment, the
  clock and `prefetch`. The README of each states its rule. `exit/`: the
  probes of the same feature on `exit` and calls that never return.
- `modules/`, `modules-order/` and `modules-flow/`: the probes of #1817,
  programs of several files, the second holding those on when an imported
  file's declarations are checked, the third those on variables without a
  value and missing returns. The README of `modules/` states the rule that
  explains them and how to read a program of several files, and each
  `behind.json` lists the probes on which the model is behind.
- `views/` and `view-types/`: the probes of #1225, slices that give a view,
  a `Span`, the second holding those on conversions, members and slices of
  other values. The README of `views/` states the rule that explains them,
  and each `behind.json` lists the probes on which the model is behind.
- `conditional-conformance/`: the probes of #1945, methods and conformances
  that exist only for some types. `type-of/` and `reflection/`: those of
  #1946, the type of an expression and what a program can ask of a type.
  `build-questions/`: those of #1947, `is_defined`, `CompilationTarget` and
  branches for another processor. The README of each states its rule, and
  each `behind.json` lists the probes on which the model is behind.
- `syntax/`: the probes of #1600, what program texts the compiler reads and
  which error it reports first, with a `behind.json` of their own. Its
  README states the rule. Its syntax errors are in `tests/parse/`.
- `string-members/`: the members of a stored String, opened by the review
  of #238's storage part.
- `string-methods/`, `string-spans/`, `t-strings/` and `characters/`: the
  probes of #1820, text methods and subscripts, views of a String, t-strings,
  and characters with the numbers read from text. Each README states a part
  of the rule that explains them, and each `behind.json` lists the probes on
  which the model is behind.

A program that the compiler's result differs on at `-O0` is not recorded,
as in the suite, and the sweep lists it as unrecorded.
