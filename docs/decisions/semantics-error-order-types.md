# Current decisions: semantics, the order of the type phase

This page continues [semantics-error-order.md](semantics-error-order.md)
with the order in which the type phase, the compiler's first pass,
reports a program's errors. Which error of a rejected program is the first
is then settled by the uses of its declarations,
[as names need them](semantics-names.md).

## Recorded declaration order

The parser records the positions of all functions, structs and their
members. The checker uses this order when each occurs exactly once.
A missing, repeated or out-of-range entry anywhere selects the complete
default order for the program. It visits the structs in list order,
each struct's fields, initializer, destructor and methods, followed by
the free functions in list order. An empty program order uses the same
default. The human ruled this on 2026-12-03 (#458, ADR-2026-11-21-1941).

## The order of the type phase

The type phase follows the order of the compiler's first pass (#96 part
6, `checkTypes`), probed on the pin
(`order/type_*`, `tests/sweep/order6/`):

1. A struct of the name of another struct or of a function comes first.
2. Visit declarations by first occurrence of each name (`typeOrder`).
   Check all overloads of a free function there, in source order, each
   signature and body before the next signature (#854, `order/type_854_*`).
   Flow keeps source order. Check the name, then at most one `out`,
   then each parameter and the result. A list or an array in a parameter
   or result can trigger [struct resolution](semantics-error-order-structs.md)
   at the function's place. After resolution `main` must take and return
   nothing. After the first body, a redefinition's signature precedes
   `duplicate`. An unknown result type prevents overload resolution and
   takes priority over a duplicate, even when the only call fits the first
   declaration (#960). A second `main` with any parameter other than `out`
   gets `noMain` instead (#852, `tests/sweep/main852/`). Resolve each
   [struct's declaration](semantics-error-order-structs.md) here unless
   an earlier declaration already resolved it.
3. Then each struct in the order of the declarations, its members by
   name: a name's declarations are checked together, in their order, and
   the names in the order they first appear, so a method that redefines
   an earlier one of its name is rejected there, before the names that
   follow, and an earlier body of its name comes first (#360). Its
   initializer and methods are checked there, signature and body, and its
   destructor's body; a destructor's signature is checked in step 2. The
   copy initializer the compiler synthesizes is checked right after
   `__init__`, where a field that holds an `ImplicitlyCopyable` struct by
   value, in a struct that declares `Copyable` or `ImplicitlyCopyable`,
   also meets, field by field, the cycle that the compiler finds when it
   asks whether that struct can be copied trivially; a field that cannot
   be copied is its error first. That search enters only structs that can
   be copied, by value and through arrays, and the struct checked is not
   on its path (`copyCycle`, `order/type_cycle_copy_*`, #1401).
   Otherwise such a cycle comes after the last member, when the compiler
   asks whether the struct's fields can be destroyed trivially; then the
   copy initializer of a struct that declares no `__init__`, with the
   same copy search as after `__init__`; then the cycle that the compiler
   finds when it asks whether the fields can be moved trivially. Each
   search goes through the fields in order, by value and through arrays,
   and reports the first struct it enters a second time, which need not
   be the struct being checked (`cycleThrough`, `order/type_cycle_late_*`,
   #1394). A struct it has searched to the end is not searched again. The
   search for trivial destruction enters no struct that declares
   `__del__`, and a struct that declares one does not run it; such a
   cycle comes in the search for trivial moves (`deinitCycle`, #1401).
   A body that implicitly copies an `ImplicitlyCopyable` struct, by `var
   y = x`, a `var` argument, `return x`, an assignment or a literal, runs
   the copy search from it where the body is checked, and its cycle is
   the error there, located at the struct on it (`requireImplicitCopy`,
   `order/type_cycle_body_copy_*`, #1417); `.copy()` does not. Such a
   cycle comes as an implicit copy does, after every misfit of the same
   call, declaration, assignment, `return` or literal (`copyTier`,
   `copyLast`), and after the misfit of an operator with a place on its
   right (`checkBinary`). The getter that an assignment through
   `__setitem__` types copies nothing (`checkSetter`). A hidden type, `valueAsType`, takes its
   place in that order like any error (#193).

## Resolving a signature where a body first uses it

The compiler resolves a free function's or a method's signature where a
body first refers to it, and reports its error there, ahead of the rest
of that body and of the bodies after it (#231, `calleeResolution`),
probed on the pin (`order/sig_231_*`). With no such use, the type phase
reports it at the declaration, in step 2 for a free function and in step
3 for a method. A use resolves:

- for `f(...)`, all overloads in order, even for an ambiguous call or
  no match (`namedFuns`, #854). Check each name, `out` parameters,
  parameters with structs reached through lists or arrays, result,
  conventions, then origin names and finally the remaining
  register-passable origins (`funResolution`). Arguments follow,
  so `f(zz, mk())` with `def f(P: Int, q: P)` is `valueAsType`. A
  parameter of type `S` does not resolve `S`. In
  `def f(a: Int, s: S) -> ref [a] Int` the origin precedes a duplicate
  field of `S`.
- for `u.m(...)`, `S.m(u, ...)`, a subscript `u[i]` or `u[i] = v`, the
  struct's declaration (`resolveStruct`), then the method's signature
  (`methodResolution`), before the arguments are typed. The
  conformances of the structs that the signature names are checked there
  too (`resolveMethod`). A
  subscript's receiver is typed first: `xs[zz][0]` with a bad getter is
  `zz`'s error. `u[i] = v` resolves `__getitem__` and then
  `__setitem__`, and a subscript, read or
  assigned, of a struct with a setter and no getter resolves the setter
  before its missing getter (`missingGetter`). Looking one
  method up resolves no method of another name, so `1 + u` with a
  good `__radd__` leaves a bad `__neg__` to step 3;
- for `a op b`, `-u`, `not u`, `p += e` and a mixed `and` or `or`, the
  method that inference calls, once the operands are typed, as the
  call's misfit: so `-zz + u` reports `zz`. For `a op b`, the forward
  method of `a`'s struct, and the reflected method of `b`'s struct only
  when the forward one is missing or does not fit, by its operand's type
  or by a receiver that cannot be passed with its convention; a method
  whose resolution fails is called, so its error is the misfit. So `1 +
  u`, whose `__radd__` takes only `self`, is `arityMismatch` before the
  misfit of `Int`'s `__add__`, and `u + v` is rejected at a bad
  `U.__add__` even when `V.__radd__` fits;
- for `a and b` and `a or b` with both operands of the same struct type,
  its `__bool__`, once the left operand is typed and before its copy,
  for a `var` or `deinit` `self` too;
- for `ref r = e`, where `e` is a call whose callee's resolution fails,
  or a test with `not`, `and` or `or` whose operand's `__bool__` or
  method fails, or whose operand is a call that two overloads fit
  equally well (`testMisfit`), that error, before `e`'s missing origin.

A use resolves no struct that the declarations have resolved in their
order, up to the first that fails (`resolvedInOrder`): the compiler
resolved it at its place, where a cycle closes at the struct its
resolution started from. So with `struct B: var as_: Array[A, 1]`
declared before `A`, whose `__deinit__` makes it go on only through
`Array[Array[B, 1], 1]`, `a.m()` in a later body finds `A` resolved,
while a body before both `B` and `A` would resolve `A` there, and the
cycle would close at `B` (#790). The `__call__` of a value called is
resolved, as an operator's method is, once its arguments are typed.

A method's signature is resolved in this order (`methodSignature`), at a
use and at the declaration: the types of its parameters and its result,
then the names of its origin (`originNames`), the remaining
register-passable origins (`registerOrigins`) and its receiver ("self
argument must be present in instance method", `invalidSelf`). Last come
the number of operands of an operator method and any result requirement (`operatorMisfit`). So `def other(a: Nope)` is
`unknownVariable`. An origin on a `read` `Int` comes before a missing
receiver and before a wrong number of operands. Using a declaration
`def __radd__() -> Int` as `1 + u` gives `invalidSelf`.

The pin counts all parameters except `out` as operands (#215).
`__pos__`, `__neg__`, `__bool__`, `__invert__`, `__await__` and
`__mlir_i1__` take one. The comparisons, `__is__`, `__isnot__`,
`__contains__` and the arithmetic, matrix, shift and bitwise methods
(including reflected and in-place forms) take two. Only `__pow__`
and `__ipow__` allow a third. The check applies even to unused methods.
A call by name such as `T.__truediv__(t, zz)` reports the wrong count
before `zz`. Only operators that inference calls share the late
resolution of their syntax (#859).

A second declaration with a wrong operator count or result
resolves before redefinition, at first lookup of that name or after
the first declaration's body when unused. Its types, origin and receiver
still come first (`order/operator_repeat_*`, #215).

After the count fits, an in-place method returning a value other than
`None` or any reference gives `invalidReturn` (#200). This holds for
`__iadd__`, `__isub__`, `__imul__`, `__itruediv__`, `__ifloordiv__`,
`__imod__`, `__ipow__`, `__imatmul__`, `__ilshift__`, `__irshift__`,
`__iand__`, `__ior__` and `__ixor__`. A free
function with such a name, or named `__await__`, is held to the same
count and result (#1123), and no struct has a method `__new__` (#1173):
[error-places](../../tests/sweep/error-places/README.md).

After the count fits, `__mlir_i1__` requires the result
`__mlir_type.i1` (#1172), outside the subset. The compiler rejects
an omitted result, `Bool`, `Int`, `None`, a reference and an `out`
result alike (`invalidReturn`). A bad result type name still comes
first. An unused method is resolved after the free functions' bodies.
At `x.__mlir_i1__(unknown)` or `T.__mlir_i1__(x, unknown)`, the result
error precedes the argument error. It also precedes a later declaration
of the same name (`order/mlir_i1_result_before_overload`).

A free function with a name in `operatorArity` other than an in-place
name or `__await__` gives `notAMethod` (#1174). This holds for all 40
names even at the right count, including both two and three operands
for `__pow__`. The compiler resolves the name at the declaration or at
a call that comes first. The name precedes errors in the signature,
body or call arguments. With an earlier unrelated body, its own type
error still wins (`order/free_operator_after_prior_body`). Repeated
declarations keep their name, so a call before them reports
`notAMethod` even if it would otherwise match no overload.

A `deinit` `self` is accepted as a `var` one, at a use as at the
declaration (#361), so `a or T(zz)` with `def __bool__(deinit self)` is
`zz`'s error (`order/logic_left_deinit_*`).
A register-passable `mut` or `var` parameter in the origin is
`escapingReference` after the origin's names and before the receiver, as is a
`read` parameter of a struct declaring `RegisterPassable`
(`registerOrigins`, #225, #888). Where a signature allows a reference
result, its type can be `None`. The body has no location of that type to
return, so reaching its end is `missingReturn`, and `return None` or a
returned value is `escapingReference` (#835).

At a use, a register-passable origin without `ref` is always
`escapingReference`; at the declaration, only when no declaration that
the compiler may resolve first fails (`resolvesBefore`, the human's
broad rule of 2026-12-02). So a callee declared before the body, whose
origin error the broad rule held back at its place, reports it at the
use, as the pin does (`def f(a: Int) -> ref [a] Int` called from `main`
with a method lacking a receiver declared first is `escapingReference`). A
struct's own methods are checked after the free functions, so a use
there comes after an error in any free function. The model names the body that looked
the callee up as where it was found; the compiler's message points at the
declaration.

The broad rule only tells whether a program is rejected. Which of its errors is
the first is found by going through the declarations in their order, where the
origins of a free function are resolved with its signature, before the methods of
every struct (`resolveFun`, #1031). A name in an origin that is no parameter is
`escapingReference` when something declares it, and otherwise `unknownVariable`
(`strayOrigin`, #440).

At its own place, a function's origin precedes its body and the fields
of a later struct named by a bare parameter type (#225). The broad rule
starts from the earlier declarations in `typeOrder`. With `f()`, then
`g(x: Nope)`, then `f(mut a: Int) -> ref [a] Int`, the origin of the
second `f` comes before `g`'s parameter type. Move `g` before both and its
parameter type comes first (#854, `order/type_854_origin_before_signature`
and `order/type_854_signature_before_origin`).

Still open: a subscript read
resolves its setter after its getter. An operator method, a getter or a
`__call__` called by
name resolves before its arguments, which the model cannot tell from
`Q.__getitem__(q, 0)`, from a subscript and from the operator or the
call of a value (#859).
