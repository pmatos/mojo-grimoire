# Current decisions: constructs outside the subset

This page continues [semantics-parser.md](semantics-parser.md) with the
constructs that the subset excludes, and how the model finds them. A page
that cites a construct by its ruling links here.

## Outside the subset

A program outside the subset ends with exit 3, never with a checker error
class: a class claims that Mojo rejects the program, and the compiler may
accept it. The human ruled this on 2026-11-20. What the parser cannot read
is a syntax error. For exclusions known before execution,
`MojoGrimoire.Parse.Subset` finds them and
`MojoGrimoire.Parse.Outside` names what it finds (#180). The model
uses types to find excluded members, range operations and loop sources.
The other exclusions need only the syntax and names in scope. The model
checks those on the parsed program before inference rewrites `p += e`
and a `print` statement that is a call into other forms. The program is
outside the subset wherever the construct stands, whatever other error
it has. A syntax error anywhere comes first.

For those exclusions the driver prints `outside the subset: line N: MESSAGE` on
standard error and exits with 3. `N` is the line where the statement that
holds the first construct in the order of the file starts, or for an
overload the line of the `def` that repeats the name, and `MESSAGE`
names the construct: `` a string literal outside `print` ``,
`` a range length, reversal or overloaded type name ``,
`` the range member `bounds` ``, `` the range member `__next__` ``,
`` a `for` loop over an iterable other than `range`, a list or a list iterator ``,
`` the function `f` used as a value ``,
`` an overloaded function `f` ``, `` an overloaded method `S.m` ``,
`` a type argument applied to the struct `List` ``,
`` the member `try_index` of a list ``, `` the member `m` of an array ``,
or `` the compile-time member `T` ``.
To resolve these types, `MojoGrimoire.Parse.typedOutsideSubset`
walks each body as the other check does, inferring each statement from
the types of the variables declared before it. Within the two body
walks an excluded `for` starts at the header, before its iterable or
body on the same line. This includes any bindings generated for the
iterable's receivers. The separate checks of type applications,
`out self` and overload declarations keep priority on a tie. For other
ties between the two body walks, the one before inference takes priority.

Overloads of a free function, and of a method that a program calls by
its name, `p.m(…)` or `S.m(…)`, are not excluded (#417): inference keeps
each declaration of the set under a name of its own (`f`, `f$1`, …) and
makes each call name the declaration that fits its arguments best, by the
fewest implicit conversions, then the fewest convention mismatches, then
the fewest bound parameters, as the pin picks them. A call that none
fits is "no matching function in call to 'f'", `noMatchingInit`, or "no
matching method in call to 'm'" for `p.m(…)`, `noMatchingMethod`. A
call that two fit equally well, "ambiguous call to 'f'", is
`ambiguousCall`, by the ruling of 2026-12-10 (#761). Two
declarations of one name whose parameters, but `out` ones, match are a
redefinition unless their results tell them apart: a result of a type not
used by value, from an `out` parameter, differs from one of such a type
from `-> T` or from an `out` parameter of another name, so `def f() -> T`
and `def f(out r: S)` are overloads, and `def f(out r: Int)` and
`def f(out q: Int)`, `def f(out r: S)` and `def f(out r: T)`, or
`def f()` and `def f(out r: S)` are not.

The excluded constructs, each temporary:

- A string literal outside a message in `raise` or `Error` (#974) or a
  call of the standard library's `print`, such as `P("a")` (#175),
  `len("a")`, `xs["a"]` or `List[Int](range(u + "a"))`. The [Phase 1 subset](process.md#phase-1-the-core-calculus-in-lean)
  had no string type. A [stored String](semantics-strings.md) can now
  supply a value. The exclusion concerns quoted literals. A variable or a
  parameter named `print`, or a function or a struct of the program of
  that name, makes a `print` call a call of it, so its string literals are
  outside the subset too (#244). Covering them is #238.
- A `for` loop over anything but a range value, stored or direct
  ([range loops](semantics-loop-exits.md#range-loops), #1029),
  a list or a [list iterator](semantics-loop-exits.md#list-loops) (#1214).
- An explicit [remaining length](semantics-list-ranges.md#remaining-length)
  above `Int.MAX` is [unresolved](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7764701447)
  (#239). This depends on the live value. Only a call that reaches
  such a query stops with exit 3. Preserve preceding output and
  report `outside the subset: a range length above Int.MAX` on
  standard error without a line number. Construction, indexing,
  iteration and later lengths that fit remain available.
- The [overloaded name](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7763586642)
  case (#934) includes a range value supplied to a variable
  or a parameter annotated with the overloaded name `range`.
  [Writes and references to fields](semantics-list-ranges.md#editing-the-fields)
  work for all three forms. [Range subscripts](semantics-list-ranges.md#range-subscripts)
  apply to a range named `List` or `Array` even in a type annotation
  ([#232](conformance-classes-types.md#a-variable-named-list-or-array)).
  Both `reversed` and `__reversed__` produce a distinct type.
  Their behavior and the private count queries with their own
  constraints are tracked in #1387. A malformed range constructor or
  method call directly inside `reversed` remains outside the subset.
  [Explicit iteration](semantics-list-ranges.md#explicit-iteration)
  is supported. A bare method name such as `r.__next__` used as a
  value remains outside.
  Otherwise the wrong arity of a range constructor
  gives no receiver for an excluded member. A later use, even through
  a copy or an alias, retains the constructor's `noMatchingInit`.
  The same applies to a range method with the wrong number of
  arguments. A named initializer gives `noMatchingMethod`, and an
  iterator method called with an argument gives `arityMismatch`.
  The tuple returned by `bounds` depends on #1332.
  Function names as type arguments, such as `List[range]`, remain
  #1389. The [value rules](semantics-list-ranges.md#stored-ranges)
  apply when no declaration in scope hides `range` (#176).
- On a function of the program used as a value, which the model supports
  since the human's ruling of 2026-12-10 (#418,
  [semantics-function-values.md](semantics-function-values.md)): a
  transfer `f^`, a subscript `f[0]` or `f[0] = 1`, a field `f.x` and a
  method `f.m()` of the function's name, tracked in #932 and #933,
  and, used as a value, an overloaded function, a
  function with a `ref` parameter or one whose result is a reference. An
  assignment target, `f = 5` or `f += 1`, is `immutablePlace` (#431). A
  variable or parameter of its name hides it for the rest of its block.
- Two functions, or two methods of one struct, initializers included, of
  one name that the compiler takes as overloads, by the same ruling
  (#408), where the model does not resolve their calls yet: overloads of
  `print`, `len` or `range`, whose names are the standard library's too;
  of a method that the language calls by a construct of its own, an
  operator, a subscript, a test, a call of a value, a construction or a
  copy, whose name is a special name `__m__`, initializers included, or
  `copy`. The compiler takes two declarations of one name as overloads
  unless their parameters, but `out` ones, match in order, in type, with
  `Self` as its struct, and in the kind of their
  convention: `imm` and `mut` are one kind, `var` and `deinit` another,
  and `ref` a third. The names of the parameters and the results are not
  compared, so `def f(a: Int) -> Int` and `def f(b: Int) -> Bool` match.
  A match whose results do not tell the two apart, as above, is a
  redefinition ("redefinition of function 'f' with identical
  signature", "cannot overload on return type", "cannot overload on
  argument conventions"), and the name keeps the checker's `duplicate`,
  the class the human ruled for those messages on 2026-12-02 (#319), and
  for the return type's on 2026-12-10 (#761). A free `main` takes no
  overloads, nor a free function with an operator name reserved for
  methods (#1174), nor a destructor (`__deinit__` or `__del__`, which
  takes `deinit self` or `var self` alone),
  a name that is also a struct's, a field's of the method's struct, or a
  method of a struct declared twice, nor declarations of which one the
  compiler rejects alone: a parameter name repeated; a parameter or result
  type that is not one of the program, such as `Self` outside a struct,
  `List[None]` or a function; a `deinit` parameter outside a method or not
  of its struct's type; an instance method with no receiver or one of
  another type than the struct, even after an `out` result; an
  `__init__` without `out self`; an origin that
  names no parameter passed as a location; an operator method with the
  wrong operand count or an invalid declared result (#215, #1172). The
  compiler rejects those for other reasons,
  and the checker keeps its class. Two `out` parameters, or one beside a
  result, are no declarations of this list: the parser rejects them, as
  the compiler fails to parse them (#448). A later free function of the
  name of an earlier one that is no overload of it, a second `main`
  included, is rejected where the first of its name stands, after its
  own signature: as a redefinition, or a second `main` that takes
  anything but `out` parameters with its shape, `noMain` (#852). Where
  the other parameters match, an `out` parameter is compared as a result
  (`Declared.distinct`), as above. A second `__init__` of one signature
  is no overload: the compiler rejects it as a redefinition, and the
  checker reports the `duplicate` at the struct's declaration, at the
  second of the two, once every earlier initializer is checked whole, and
  before its fields' types (`checkInits`, #419, #882). A second destructor, under either name, is
  `duplicate`: the parser keeps every declaration in source order, and the
  checker reports the redefinition where the compiler resolves the
  struct (#364). A destructor's parameter may have any name in the
  compiler. The model records the destructor's receiver as `self`,
  so its body cannot refer to a different declared name (#364).
  A destructor is declared `deinit
  self` or `var self`; the compiler accepts either, warns that `__del__`
  is deprecated, which the model does not record, and crashes when a
  value of a struct whose destructor takes `var self` is destroyed, so
  the model runs it as the fixed compiler would and no suite program
  instantiates such a struct (#364).
- `List[…]` or `Array[…]` where the program declares a struct of that
  name: the compiler resolves the name to the struct, which takes no type
  arguments, and rejects the type with "'List' has no free parameters;
  remove the extra binding", a message no class of the model maps. The
  model reports it at the line of the name (`shadowApplication`) and exits
  3, as this ticket leaves the reading of the application unmodelled. A
  bare `List` or `Array`, with no `[…]`, is a syntax error, which the
  compiler accepts for the program's struct and for the standard library's
  type with an elided element type; it stays unread for the same reason.
  A `List[…]` or an `Array[…]` whose name the program does not declare a
  struct of keeps the builtin type. In a type, `Int`, `Bool` and
  `String` name the struct when the program declares one of that name.
- The human ruled on 2026-12-11 (#977) that a compile-time member on any
  receiver is outside the subset until compile-time parameters are
  modelled in Phase 6. This applies to reads, calls and assignments.
  The rejected alternative was to model types as values and evaluate the
  flags now. The receiver's inferred type determines which names count
  (`MojoGrimoire.Parse.compileTimeMember`), as probed on the pin.
  - Lists and arrays have `T`, `IteratorType`, `IteratorOwnedType` and
    three flags, `__unsafe_is_trivially_copyable`,
    `__unsafe_is_trivially_movable` and `__unsafe_is_trivially_deinitable`.
    The 1.4 nightly renamed them from `__copy_ctor_is_trivial`,
    `__move_ctor_is_trivial` and `__del__is_trivial`, which are now
    unknown attributes (#1399). Array-specific members are tracked in #982.
  - A `String` has the three flags (#238).
  - `Int` and `Bool` have the flags, `MIN`, `MAX` and
    `ConversionToPythonErrorType`. An `Int` also has `MIN_FINITE`,
    `MAX_FINITE`, `DTYPE`, `dtype`, `device_type`, `length`,
    `ParamListType`, `static_value`, `is_static_value`, `is_tuple` and
    `is_value`. Each can stand on the right of `comptime K = x.member`.
  - A struct has the move and destruction flags. It has the copy flag
    when it is copyable. A field or method it declares, even one named
    `T`, is checked as usual. A value of type `None` has no such members.
  - Missing attributes remain errors, including the copy flag on a
    move-only struct. A member of a prelude name such as `Int.MAX`
    is a separate gap (#1036).
- A member of a value that inference types as an array that the
  compiler accepts and whose types the model does not have yet, such as
  `a.write_to(w)`, `a.__iter__()`, `a.get_type_name()`, `a.__hash__(h)`
  or `a._array`, by the human's ruling of 2026-12-10 on #911, which the
  ruling on #912 extends to an array. The list is
  [semantics-array-methods.md](semantics-array-methods.md); a member of
  that name of a struct, or of a value whose type inference does not
  give, is checked as usual.
- An `__init__` of a `@fieldwise_init` struct is compared with the
  initializer that the compiler synthesizes, by a rule of its own (#449).
  One that takes, after `out self`, one parameter per field, of the
  field's type in order, each `imm` or `var`, is "'S' has an explicitly
  declared fieldwise initializer", and the checker rejects it as
  `duplicate` when it resolves the struct (`repeatsFieldwise`). Any other
  is an overload of the synthesized one, such as `x: Bool`, `ref x: Int`
  or `var x: Int, mut y: Bool`, which the compiler accepts, or `mut x: Int`.
  The pin crashes on the `mut` ones whose fields are each an `Int`, a
  `Bool` or `None`, and a later nightly accepts them as overloads (D-0016). A single
  explicit initializer beside the synthesized one is in the subset
  (#1405). Construction chooses between them by the usual overload
  ranking, counting each field passed by value as `imm` and the rest
  as `var`. A tie names `__init__`. Multiple explicit initializers
  that form an overload set remain outside the subset (#417).
- A use of a member of the standard library's `List` whose types the
  model does not have yet, called, read, assigned or named without a
  call, such as `xs.try_index(2)` or
  `xs._storage`, by the human's ruling of 2026-12-10 (#911), until each
  type's own issue models it (#975). The members, and a name that `List`
  lacks, which stays `unknownAttribute`, are listed in
  [semantics-list-methods.md](semantics-list-methods.md#outside-the-subset).
- A use of a String member that the model has no operation for yet,
  such as `s.find(t)` or `s * 2`, by the human's ruling of 2026-12-17
  on #243 ([semantics-strings.md](semantics-strings.md#not-yet-modelled)).

A separate walk (`MojoGrimoire.Parse.typedOutsideSubset`) infers each
statement from the types declared before it and reports the line of the
statement too. Of the constructs found by the two walks, the first in
the file wins. A program whose first such construct follows an error of
another class, such as `var b: Bool = 1` before `print(xs.try_index(2))`, is
outside the subset as any other, where the compiler reports that error.

Constructs that the checker still rejects with a class where the compiler
accepts them, and that no ruling puts outside the subset, are not
excluded: they wait for the human's ruling. The remaining
standard-library calls are tracked in #243. The other constructs are
tracked in #183, #198 and #222.

The suite cannot compare exit 3, so it holds no program with one of
these constructs. The human ruled on 2026-11-21 (#180) that the four suite
programs that held one leave the suite, with `#guard` tests in
`MojoGrimoireTest.Parse.Subset` covering their exit 3, line and message:
`rejected/range_string_argument` and `rejected/range_of_range`, which the
compiler rejects as `noMatchingInit`, and
`rejected/no_matching_method_index_string` and
`rejected/no_matching_method_pop_string`, as `noMatchingMethod`.
The range work (#239) restored `rejected/range_of_range` as
`noMatchingInit`. The other
three still await strings (#238).

Every exclusion is temporary. The goal is a model of the whole of Mojo, so
each excluded construct is future work, not a boundary of the design. Only
the human adds a construct to the excluded list. An agent never excludes a
construct to make a disagreement with the compiler go away, because the
suite cannot compare exit 3 and would hide it.

## Instance method receivers

On the pin, `def swap(t: T, k: Int)` in `T` takes `t` as its receiver
for both `u.swap(2)` and `T.swap(u, 2)` (#1128). The first input may omit
its type or use `Self`. A receiver named `t` binds only `t`. A later
input named `self` needs a type and binds that name independently. The
convention still governs borrowing, mutation, copying and transfer.
The printer preserves an explicit `imm` before names like `read` which
would otherwise be taken as conventions, including removed ones.

An origin names the declared parameter. In `swap(t, mut self: Int)`,
`ref [self]` names the second input and gives `escapingReference`
because `Int` is register-passable. A register-passable receiver can
supply an origin when passed by `ref`. The `named_receiver_origin_*`
programs cover both cases (#225, #888).

The receiver's name does not distinguish overloads. A second declaration
with a missing or wrongly typed receiver or a missing input type resolves
its signature at lookup. Without a use the first declaration's body
comes first. See the `named_receiver_*` programs and
[missing types](conformance-classes-types.md#missing-method-argument-types).

An `out` result can precede or follow the receiver. The signature leaves
it out before separating the receiver from the remaining inputs, and
argument preparation uses that same signature. The `named_receiver_order_*`
programs check argument evaluation and the destruction of receivers for
both call forms. An initializer still requires `out self` (#1227).
Explicitly typed `out self` and untyped `out r` results have separate
limitations (#1230).

Operator syntax takes the same receiver as an explicit call. With
`def __add__(out r: Int, t: T, k: Int)` and body `r = t.n + k`, both
`u + 2` and `T.__add__(u, 2)` add two to `u.n`. The operand count
excludes the result (#215). A separate gap remains in `and` and `or`
when `__bool__` returns a `Bool` through an `out` parameter, even with
a receiver named `self` (#1255). The `named_receiver_logic_*`
controls cover direct calls, `if`, `while`, `not` and ordinary
arrow results.

Receiver names do not affect the rules for free operators (#1174).
After a valid call of an `__add__` method with a leading result, a
free `__add__` still gives `notAMethod`. If lookup first encounters a
repeated method with a wrong receiver type, `invalidSelf` wins. A free
`__iadd__` or `__await__` can coexist with a method of the same name.
The `named_receiver_free_*` programs cover these orders and both calls.
