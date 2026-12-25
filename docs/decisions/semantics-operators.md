# Current decisions: semantics, operators and calls on structs

This page continues [semantics.md](semantics.md) with what an operator, a
subscript or a call means when its operand is a struct of the program.
[semantics-comparisons.md](semantics-comparisons.md) has arrays, lists and
`Bool`s, [semantics-own-operators.md](semantics-own-operators.md) overloads.

## Methods that a struct declares

An operator or a call on a struct value calls the method that the struct
declares itself, with the operand read by reference, as the pinned nightly
does. The human ruled this on 2026-11-20 (#191,
option A). Inference (`MojoGrimoire.Parse.Dispatch`) makes such an
operator a call of the method as a function, `S.m(r, …)`, with the
receiver first, which the checker, elaboration and the interpreter treat
as any other call: `t + 1` on a `Movable` struct copies nothing and
leaves `t` usable, a method whose `self` is `mut` needs a receiver that
may change, `var self` copies a place implicitly, and a temporary
receiver, such as `T(5) + 1` or `-(-t)`, is destroyed right after the
call. The operator's result has the method's declared type, whatever it
is: `t < u` may give an `Int`.

- A call written through the struct's name, `S.m(r, e…)`, where no
  variable in scope is named `S`, is that same call of the method as a
  function: `r` is the first argument, passed by `self`'s convention, so
  `T.same(t)` borrows `t` for a `read` or `ref self`, `T.bump(t)` needs a
  place that may change for a `mut self`, `T.take(t^)` moves a `var self`
  receiver, and a temporary receiver, such as `T.same(T(5))`, dies after
  the call. Inside a struct's own methods, initializers and destructor,
  `Self.m(…)` is the same call through the struct's name.
- A binary operator `a op b` calls the method of `a`'s struct that `op`
  names (`__add__`, `__sub__`, `__mul__`, `__floordiv__`, `__mod__`,
  `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__`, `__ne__`) when `b`
  fits its parameter. Otherwise it calls the reflected method of `b`'s
  struct when `a` fits it. A method fits only when its operands can also
  be passed with their conventions: a `mut` parameter, `self` among them,
  takes only a place that may change, or a call that returns a reference
  it may change through, so `1 + t` on a read-only or temporary `t` whose
  `__radd__` takes `mut self` is the left operand's `noMatchingMethod`. A
  `ref` binding may change what it points to as the reference it is bound
  to may, also when that is the result of an operator or of `__call__`,
  which returns a reference through a `mut` parameter. A list literal
  operand is passed to the method as a call passes it: to a `mut` or
  `ref` parameter as a temporary, never as the place it holds. The reflected methods are `__radd__`, `__rsub__`, `__rmul__`,
  `__rfloordiv__` and `__rmod__` for arithmetic; `__gt__`, `__ge__`,
  `__lt__` and `__le__` for `<`, `<=`, `>` and `>=`; and `__eq__` and
  `__ne__` for themselves. The reflected method is tried whatever `a` is: an `Int`, a
  `Bool`, a list, a struct of another type or of the same type, one that
  lacks the method or one whose method does not fit. The operands are
  still evaluated left to right: `pr(1) + mk(2)` prints `pr` first.
- When neither method fits, the left one is called and the checker
  reports its misfit, such as `t + True` (`typeMismatch`). With no left
  method, the operator stays as it is, and the checker reports what the
  left type lacks (`missingMethod`) or the misfit of its built-in operator
  (`1 + t` is `noMatchingMethod`). `!=` never falls back to `__eq__`, nor
  any operator to another of the left operand's methods.
- `-a` calls `__neg__`. `~a` calls `__invert__` (#978), giving `-a - 1`
  on an `Int`, logical negation on a `Bool` or a struct's method result.
  `not s` inverts `s.__bool__()` instead, so `BI(2)` whose test gives
  `2` gives `-3` under `not`. A struct test result dies after its
  `__invert__` call or passes by value. A result without `__invert__` is
  `missingMethod`, a `mut self` is `immutablePlace`, and a method that
  takes another number of operands is `arityMismatch`; the whole `not s`
  has that method's result, so an `Int` result is a condition and an
  arithmetic operand as an `Int` is. `a and b` and `a or b` convert each struct operand with its
  `__bool__`, unless both operands have the same struct type: then they
  give the operand that decides, tested by reference. A place that
  decides is copied, so a place of a struct that is not
  `ImplicitlyCopyable` is `implicitCopy`; a temporary is moved, so a
  `Movable` struct is accepted: a temporary left operand is moved out
  when it decides, and destroyed when the right one does. The right operand is evaluated only when the left
  one does not decide. What the left operand last uses dies once it is
  tested, before the right one runs; when the left one decides, what the
  right one would have used dies first. `Bool` operands follow the same
  order, as the pin does: the human ruled on 2026-11-20 to keep this
  order in #191.
- The test of the left operand, when both have the same struct type, is
  checked as the call of `__bool__` that the other operands get: what
  `__bool__` returns must be a `Bool`, which the compiler converts with
  `__mlir_bool__`, or the operator is `missingMethod`; a `mut self` takes
  only a place that may change, and a place that may not or a temporary
  is `immutablePlace`, as the compiler reports both (#81).
- The compiler converts the left operand of `and` or `or` before it
  looks at the right one (#357), and so does the model. After the left
  operand's own errors, its conversion comes first: a type that lacks
  `__bool__` (`missingMethod`), then the call of `__bool__`, its
  receiver's mutability or its `var self` copy, then a result that is no
  `Bool`, a struct included: with `B.__bool__(var self) -> W`, `B(1) or c`
  is the copy's `implicitCopy`. Only then come the right operand's errors, an unknown name
  included, and its own conversion: `v and a`, with `V` lacking
  `__bool__` and `a` a `read` operand of a `mut self` `__bool__`, is
  `missingMethod`. When both operands have the same struct type, the left
  one is copied after the right one's own errors, `t0 or T(zz)` is
  `unknownVariable`, unless its `__bool__` takes a `var` or `deinit`
  `self`, whose copy comes first. A `deinit self` is accepted as a
  `var self` is (#361), in every call the pin accepts it: `and`, `or`,
  `not`, an `if` or `while` condition, a method call, on a place, a
  transfer or a temporary, and on a `read` receiver, which it copies.
  The suite's
  `order/logic_left_*` programs hold these orders, recorded from the pin.
- When both operands have the same struct type, the copy of the left
  operand into the result comes after both operands' own errors and the
  left operand's test, unless a `var` or `deinit` `self` takes it first
  (#362, `order/logic_own_*`). With `pz(x: T)`, `pz(t1 or t2)` is
  `missingMethod` when `__bool__` returns an `Int`; with a `mut self`
  `__bool__` it is `immutablePlace` when `t1` is a `read` parameter, and
  `implicitCopy` when `t1` is a variable, whose test passes, for a `T`
  that is not `ImplicitlyCopyable`. A transfer on the right comes first
  too: `pz(hl[0].t or t2^)`, with `t2` a `read` parameter, is
  `transferFromBorrowed`, and `eatT(rr^)` of a `ref` binding `rr` on the
  right is `transferFromElement`. A misfit inside the left operand comes
  before every copy: `pz(idT(lT[0] or bv) or t1)` is `typeMismatch`. The
  pin keeps this order in a subscript's index too, and so does the
  model, with the copy that a `var` or `deinit` `self` takes first there
  as well (#356): with `T(Copyable)` and `__bool__(var self) -> Int`,
  `lT[pz((t1 and t2))].n` is `implicitCopy`. A call that returns a reference into a
  temporary origin argument is passed by reference, as the pin passes
  `pz(same(T(1)))` and `same(same(T(1)))` (#80), so
  `pz(same(same(T(1))) or t2)` is the `mut self` receiver,
  `immutablePlace`, on both.
- The copies of an operation's operands, into its result too, are part
  of its own expression, so they come before the misfit of the operator
  or the call around it, as the pin reports them (#363,
  `order/call_own_*`): with `M` `Movable`, `3 + (m or m2)` and
  `3 + idM(m)` are `implicitCopy`, and `3 + same(m)` is the misfit,
  since only the copy of what a call returns a reference to comes after
  it, as it does for any other operator: `x + same(m)`, with `x` an
  `Int`, is `typeMismatch`. A call that returns a reference is typed by reference, and the
  copies inside it come first: with a `mut self` `__bool__`,
  `same(t1 or t2) or bv` is `implicitCopy`, not the temporary's
  `immutablePlace`. A literal on the right of an operator other than
  `and` and `or` is converted to the type the operator expects, so,
  unless it fits the left operand's type, the places it copies, and a
  place on the left beside it, are copied after the misfit: with `NC` `Movable`, `t == [nc]` and `i + [nc]` are
  `typeMismatch`, in an operand of `3 + …` too. `List.__add__` takes its
  right operand by `var`, so beside a list on the left, which `+` reads
  by reference, the right operand's copy comes first: `xs + sameL(ys)`,
  `xs += sameL(ys)` and `rl + [ys]` are `implicitCopy`. A literal there
  that does not fit the list's type is the misfit first: `y + [y]`,
  `y += [y]` and `xs + [m]`, with `y` and `xs` `List[Int]` and `m`
  `Movable`, are `typeMismatch` (#391). With `lb: List[Bool]`,
  `lb + [[y]]` and `lb + [[1]]` give `implicitCopy` and `typeMismatch`.
  The compiler gives `typeMismatch` and `noMatchingInit` (#188).
- A `var self` `__bool__` gets a copy of the left operand of `and` or
  `or`, on either path, even of a temporary or `p^`, since the left
  operand may be the result: a struct that is not `ImplicitlyCopyable`
  is `implicitCopy`. On the left of a mixed `and` or `or`, the copy comes
  from a borrow of `p^`, so `print(a^ or False)` leaves `a` usable. With
  two operands of the same struct type, `p^` moves the value (#84,
  [transfers](semantics-transfers.md)).
  A temporary converted by `__bool__` dies once it is
  copied, before `__bool__` runs (`mk(2) and True` prints `del 2`, `bool
  2`, `del 2`); one that the operator may give, of the same struct type
  on both sides, lives until the test is done. The right operand and
  `not e` move a temporary into `self`, as a call does.
- Part 4c of #96 removed the bridge that kept `main`'s results for these
  tests. The type phase reports a statement's type error first, and a
  statement with none gives its flow error: `b = (x^ or y) and x.f` with
  `b` a `Bool` is `uninitializedUse`, `print(y or x, k)` is
  `notPrintable`, and `(y or S(xs[1 - 2], True)) + y` is `negativeIndex`,
  as the compiler reports them. The own expressions of a call's
  arguments, and of `print`'s, are typed before a misfit or an argument
  that cannot be printed, but a literal argument is not built before it
  (#89, #96 parts 9 and 4c): `f2(not m, m or m2)`, with `m` `Movable`, is
  `implicitCopy`, and `print(y or w, bi(w))`, with `T` not `Writable`,
  is `bi(w)`'s misfit, as the compiler reports them.
- The value that an assignment to a whole variable that the function
  owns, a local or a `var` parameter, replaces is not live after the
  assigned expression, whether or not the variable is used later
  (#99): in `o = O(wrap(rd(o)))`, the old `o` dies once `rd` returns,
  in `o = O(o.f or pb(p.f))` once `o.f` is tested, and in `a = a or b`,
  with `b` deciding, once `a` is, as the pin does at both levels. A
  `mut` parameter or `mut self` still loses its old value only when the
  store replaces it, where the pin destroys it at its last use too
  (#251). When the value is the target itself, as in `o = o`, or the
  operand of `and` or `or` that decides, as in `b = a and b` or
  `a = a and b` with a false `a`, the pin destroys the old value before
  it copies it, and its default level and `-O0` print different values:
  a compiler bug (#248, [D-0012](../conformance/decision-log-d0012.md),
  provisional). The model copies the value, then destroys the old one.
  As the pin does for any other target, the old value dies at its last
  use: for a fresh target that comes before the expression, and when the
  target is an operand, it comes inside the expression, at the copy when
  the target decides, so the old value dies after it; through a returned
  reference (#879), at the store, after the copy.
- A subscript `p[i]` read as a value calls `__getitem__`. When the struct
  also declares `__setitem__`, the subscript is a place: Mojo locates `p`
  and evaluates `i` in order, but calls the getter only when it reads the
  operand, once every operand of its operation is evaluated, so a later
  operand that changes or moves `p` comes first. The getters are called
  before the operation reads its other operands, so `print(x.n, x[0])`
  with a getter that changes `x` prints the changed `x.n`. A literal
  operand is built among the getters, in operand order (#782), and
  reads its elements in order. But a literal on the left of a comparison
  is built after the getter on its right. If a getter or an argument raises, the values
  made for the operation are destroyed first, the last made first (#1489
  lists what is left). `var` arguments and fieldwise struct fields
  (`copiedField`) are copied among the getters too (#1148). A reflected operator, such as
  `__radd__`, loads its right operand first.
  A getter destroys what it last uses right after it, in any operation and in a `return`, but what a getter
  that returns a reference points into, which lives until the operation
  is done, as for any call that returns a reference. The index of a
  subscript read late, such as `w[h(s)]`, is evaluated in operand order,
  so what the later operands use lives while it is.
  With no setter it is a value, and the getter is called in order.
- On the left of `and` or `or`, a subscript of a struct with a setter is
  read as one with no setter is: its getter is called once, as it is
  evaluated, and what its index last uses dies before it. The pin calls
  the getter twice when the subscript decides, and keeps the index's
  values alive for the second call even when it does not: a compiler bug
  (#211, [D-0011](../conformance/decision-log-d0011.md), provisional),
  which `known.json` lists for its six programs.
- `p[i] = v` calls `__setitem__` when the struct declares both, evaluating
  `i` before `v`. The compiler first checks the types of the getter call
  `p[i]`, then the type of `v` against the getter's result, then the
  setter call; the getter is not run, so nothing is copied for it, and a
  literal of `Int`s of the wrong length fails only after the setter's
  receiver. `v` is read as it is evaluated: a subscript read late there
  calls its getter before those in `i`, and a literal is built as a
  declared one is, inner literals in turn, before anything in `i` is read
  (#1421). An explicit `p.__setitem__(i, v)` is an ordinary call. With a getter and no setter the
  compiler checks the getter call `p[i]` by reference first. A getter that
  returns a value, or a reference that may not be changed through, makes
  `p[i] = v` `immutablePlace`, before `v` is checked. Through a reference
  that may be changed, the getter is called before `v`, stored through
  it, under a field or an element too (`h[p(0)].n = p(7)`, #1582).
- A method of a getter's element and an overloaded call take the
  subscript as [its write-back](semantics-int-index.md) says (#1582).
- `p[i] = v` and `p[i] op= v` on a struct that declares `__setitem__`
  but not `__getitem__` are `missingMethod` of `__getitem__`, as the
  compiler reports them once it has typed `p`, before `i`, `v` and a
  later pass's errors (#296).
- Where a value of a type is expected, an argument, an initial value or a
  returned value, a call that returns a reference to a value that is not
  `ImplicitlyCopyable` reports a type that does not fit before its
  implicit copy, as the pin does: `ti(g(w))` with `g` returning
  `ref [w] W` and `ti` taking an `Int` is `typeMismatch`. A getter's index
  is typed before its receiver is read, and an implicit copy in the
  index, or of a place passed to a `var` index parameter, also comes
  before a use of a moved or uninitialized receiver.
- A wrong [operator operand count](semantics-error-order-types.md#resolving-a-signature-where-a-body-first-uses-it)
  gives `arityMismatch` (#214, #215) at first lookup or after the
  functions' bodies if unused (#231). Count every parameter except
  `out`, also when choosing a reflected method. Only `__pow__` and
  `__ipow__` allow a third operand. See `structs/operator_method_reflected_out`.
  The position of `out` does not change which input is which (#1175), as
  the programs `structs/reflected_out_result_*` check.
- An in-place method must omit its result or return `None` (#200).
  This applies even to unused methods and names such as `__ipow__`
  whose operator syntax is outside the subset. A non-`None` value or a
  reference gives
  [`invalidReturn`](conformance-classes.md#values-returned-where-none-is-expected).
- `p += e`, `p -= e` and `p *= e` on a struct call `__iadd__`, `__isub__`
  and `__imul__`, with no fallback to `__add__`: a struct that lacks the
  method is `missingMethod`. The destination must be a place that may
  change, whatever the convention of the method's `self`
  (`immutablePlace`), which the compiler checks once it has typed the
  destination's indices, before it looks the method up or checks `e`.
  Through a struct's getter, the element's operator takes the getter's
  call `mut` ([its order](semantics-int-index.md), #1582).
  On any other type, `p op= e` is `p = p op e`,
  with no reflected method, and its destination is checked first, as an
  assignment's is: a destination that may not change is `immutablePlace`
  before any error of `e`, as the compiler reports it on every type
  (#204, `rejected/in_place_immutable_*`).
- A call that misses an argument is `arityMismatch` before a misfit of
  the others, as the compiler reports it (#201,
  [the order inside a call](semantics-error-order.md#the-order-inside-a-call)).
- A call `f(…)` of a variable or a parameter `f` whose struct declares
  `__call__` calls it. The variable hides a function, `len`, `range`,
  `print` or a struct of its name, also as `print(…)` on a line of its
  own; a variable whose type lacks `__call__` is `missingMethod`, as
  [semantics.md](semantics.md#the-static-checker) says. With no variable
  of that name in scope, a function or a struct of the program named
  `print` hides the standard library's, so `print(…)` on a line of its
  own calls it as any other call (#244, `basics/print_user_function_*`).
- `Self` names the struct in field, parameter, result, variable and
  list literal types. In methods `Self(…)` builds it. Outside the struct
  the type is `unknownVariable` (#203, #1000).

## What is not yet modelled

Each of these keeps the result the model gave before #191:

- Reading a field or an element of a struct subscript's value, its
  transfer, its copy and `ref r = p[i]`, which the model rejects as
  `notAList` (#198, #1582).
- A call of a field (#196).
- The order of the compiler's passes across a call
  ([semantics-error-order.md](semantics-error-order.md#calls-and-initializers)).
- `+` and `*` of lists, which the compiler's `List` declares (#188). The
  model types them as `Int` arithmetic, a type mismatch, but passes
  their operands as the compiler does: the list on the left is read by
  reference, as `__add__` and `__mul__` take a `read` `self`, and `+`
  takes the list on its right by `var`, its copy first, so `ys + ys`,
  with `ys: List[Int]`, is `implicitCopy`, as the compiler says, and
  `ys + ys.copy()` is `typeMismatch` where it runs
  (`MojoGrimoire.Check.readsSelf`, #363).
