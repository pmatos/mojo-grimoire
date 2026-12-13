# Current decisions: semantics, the order of the type phase

This page continues [semantics-error-order.md](semantics-error-order.md)
with the order in which the type phase, the compiler's first pass,
reports a program's errors.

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
2. Then the declarations in the order of the source. A free function's
   name is checked, then that it has at most one `out` parameter, and
   then its signature is resolved parameter by parameter, so that a
   struct that a list or an array parameter or result reaches is
   resolved at the function's place
   ([below](#resolving-a-structs-declaration)); `main`'s parameters and
   result are resolved, and then it must take nothing and return nothing,
   before its body. A later function of the name of an earlier one that
   is no overload of it, a second `main` included, is checked where the
   first of its name stands, after that one's body and before every later
   declaration: its signature, then a redefinition, `duplicate`, or for a
   second `main` that takes anything but `out` parameters its shape,
   `noMain` (#852, `tests/sweep/main852/`). The bodies of an overload set
   the model supports stay at their own places (#854). A struct's own
   declaration, resolved unless a
   struct before it resolved it already
   ([below](#resolving-a-structs-declaration)).
3. Then each struct in the order of the declarations, its members by
   name: a name's declarations are checked together, in their order, and
   the names in the order they first appear, so a method that redefines
   an earlier one of its name is rejected there, before the names that
   follow, and an earlier body of its name comes first (#360). Its
   initializer and methods are checked there, signature and body, and its
   destructor's body; a destructor's signature is checked in step 2. The
   copy initializer the compiler synthesizes is checked right after
   `__init__`, where an implicit one also meets a field on a cycle that
   the fixed compiler rejects, field by field. Otherwise such a cycle
   comes after the last member, and then the copy initializer of a struct
   that declares no `__init__`. A hidden type, `valueAsType`, takes its
   place in that order like any error (#193).

## Resolving a signature where a body first uses it

The compiler resolves a free function's or a method's signature where a
body first refers to it, and reports its error there, ahead of the rest
of that body and of the bodies after it (#231, `calleeResolution`),
probed on the pin (`order/sig_231_*`). With no such use, the type phase
reports it at the declaration, in step 2 for a free function and in step
3 for a method. A use resolves:

- for a call `f(...)` of a free function, the function as at its own
  place: its name, its `out` parameters, its parameters one by one, with
  the structs that a list or an array in them reaches, its result, its
  conventions, and then the names of its origin, a `var` parameter of a
  type used by value in it last (`funResolution`). It
  comes before the call's arguments are typed,
  so `f(zz, mk())` with `def f(P: Int, q: P)` is `valueAsType`. A struct named by a parameter's own type is not
  resolved there: of `def f(a: Int, s: S) -> ref [a] Int` with a
  duplicate field in `S`, the origin comes first;
- for `u.m(...)`, `S.m(u, ...)`, a subscript `u[i]` or `u[i] = v`, the
  struct's declaration (`resolveStruct`), then the method's signature
  (`methodResolution`), before the arguments are typed. Mojo also
  checks there the conformances of the structs the signature names,
  which the model does not yet do (#951). A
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
then the names of its origin (`originNames`), then its `self` ("self
argument must be present in instance method", `invalidSelf`), then the
number of operands of an operator method and the result of an in-place
method (`operatorMisfit`). So `def other(a: Nope)` with no `self` is
`unknownVariable`, an origin on a
`read` `Int` comes before a missing `self` and before a wrong number of
operands, and `def __radd__() -> Int` used as `1 + u` is `invalidSelf`.

The pin counts all parameters except `out` as operands (#215).
`__pos__`, `__neg__`, `__bool__`, `__invert__`, `__await__` and
`__mlir_i1__` take one. The comparisons, `__is__`, `__isnot__`,
`__contains__` and the arithmetic, matrix, shift and bitwise methods
(including reflected and in-place forms) take two. Only `__pow__`
and `__ipow__` allow a third. The check applies even to unused methods.
A call by name such as `T.__truediv__(t, zz)` reports the wrong count
before `zz`. Only operators that inference calls share the late
resolution of their syntax (#859).

A second declaration with a wrong operand count or in-place result
resolves before redefinition, at first lookup of that name or after
the first declaration's body when unused. Its types, origin and `self`
still come first (`order/operator_repeat_*`, #215).

After the count fits, an in-place method returning a value other than
`None` or any reference gives `invalidReturn` (#200). This holds for
`__iadd__`, `__isub__`, `__imul__`, `__itruediv__`, `__ifloordiv__`,
`__imod__`, `__ipow__`, `__imatmul__`, `__ilshift__`, `__irshift__`,
`__iand__`, `__ior__` and `__ixor__`. The result of `__mlir_i1__`,
`__new__` signatures and free functions of operator names are separate
gaps (#1172, #1173, #1123, #1174).

A `deinit` `self` is accepted as a `var` one, at a use as at the
declaration (#361), so `a or T(zz)` with `def __bool__(deinit self)` is
`zz`'s error (`order/logic_left_deinit_*`).
A `var` parameter of a type used by value in the origin is
`escapingReference` after the origin's names and before the `self`
(#888). Where a signature allows a reference result, its type can
be `None`. The body has no location of that type to return, so reaching
its end is
`missingReturn`, and `return None` or a returned value is
`escapingReference` (#835).

At a use, a `read` `Int` or `Bool` in the origin is always
`escapingReference`; at the declaration, only when no declaration that
the compiler may resolve first fails (`resolvesBefore`, the human's
broad rule of 2026-12-02). So a callee declared before the body, whose
origin error the broad rule held back at its place, reports it at the
use, as the pin does (`def f(a: Int) -> ref [a] Int` called from `main`
with a method of no `self` declared first is `escapingReference`). A
struct's own methods are checked after the free functions, so a use
there comes after an error in any free function. The model names the body that looked
the callee up as where it was found; the compiler's message points at the
declaration.

Still open: the broad rule keeps an origin error back at a function's own
place when the function's body calls a later function with a bad
signature, where the pin reports the origin first (#225); a struct is not
resolved where a body first refers to it, by its initializer or a
parameter's type (#790); and a subscript read resolves its setter after
its getter, and an operator method, a getter or a `__call__` called by
name resolves before its arguments, which the model cannot tell from
`Q.__getitem__(q, 0)`, from a subscript and from the operator or the
call of a value (#859).

## Resolving a struct's declaration

The compiler resolves a struct's declaration, in step 2, in this order
(#358, `resolveStruct`), probed on the pin (`order/type_358_*`):

1. Its conformances name traits of the prelude; the first name of no such
   trait is `unknownVariable` at the struct, before its fields
   (`rejected/struct_unknown_trait*`, #435). A free function's
   signature checks the conformances of each struct it names, at any
   depth and under any convention, right after each parameter's type and
   the result's type, so before that parameter's convention and name and
   before the origin (`resolveConformances`,
   `order/type_435_signature_*`); the rest of the struct
   waits. A struct that the signature does not name, which a field's
   name, the body or a field's type reaches, has its conformances
   checked after the origin (`order/type_435_unnamed_*`); the compiler
   checks them where a body first refers to the struct, which the model
   does not yet do (#790). Then its fields
   have distinct names, and no method has a field's name.
   Then a `TrivialRegisterPassable` struct with a destructor breaks its
   trait, `traitConformance`, before the destructor's shape, the fields'
   types and the initializers (#217, `order/type_217_*deinit*`). Then
   each destructor declaration, in source order, has the shape of a
   destructor: one parameter of the struct's type, passed `deinit` or
   `var`, and no result. The parameter may be named anything, and a
   second declaration, whose own shape holds, is `duplicate`, the
   redefinition the compiler reports at its place (#364,
   `order/type_364_*`), and no `__del__` is declared twice. Then each
   initializer, the replaced ones and the last, in the order they are
   declared, whole before the next (`checkInits`, #882): its `out self`
   of the struct's type and no result, then its parameters one at a
   time, each one's type declarable, then its convention not `deinit`,
   then the declaration it reaches resolved as for a free function
   (`paramStruct`, #769, `order/type_769_*`), then its name distinct
   from the earlier ones, and then its signature
   repeats none of the earlier initializers' (#419), reported at the
   second. This comes after a `TrivialRegisterPassable` struct's
   destructor and before its field that is not register-passable
   (`order/type_217_*repinit*`). Then the fields have declarable types,
   in their order: an initializer's error comes before a field's
   unknown type wherever the field stands (`order/type_882_*`).
2. Then, field by field, a field that is a list or an array of a struct,
   under any number of lists and arrays, resolves that struct's
   declaration at once, if it is not resolved yet, ahead of the
   declarations between the two. So `struct A: var bs: Array[B, 1]`
   reports `B`'s duplicate field before a function declared between
   them. A field of a struct type resolves nothing.
3. A struct that declares no destructor, `__deinit__` or its older name
   `__del__` (#364), gets one
   synthesized, which needs the type of each such field to be
   `Deinitable`. When the
   field's struct is still being resolved, the field closes a cycle and
   is rejected there: "field 'halves' has non-'Deinitable' type
   'Array[Pair, Int(2)]'", `recursiveStruct`. So `struct Pair: var
   halves: Array[Pair, 2]` comes before an earlier struct's field that
   cannot be copied, which the type phase reports in its step 3, and of `A: Array[B, 1]` and
   `B: Array[A, 1]` the error is at `B`'s field.
   If `A.__init__` takes a `List[B]` and `B` has a field `List[A]`, the
   field also needs `A` before it is resolved (#769). Without a path of
   fields from `A` to `B`, this is an initializer dependency. D-0006
   applies only to actual field cycles (`rejectedDependency`).
4. A struct that declares either goes on only through a field of
   lists or arrays of lists or arrays, such as `Array[Array[B, 1], 1]`,
   and is never rejected so. A struct that it resolves is rejected when
   it leads back to it.
5. Once the fields have resolved the structs they reach, no `__init__`
   of a `@fieldwise_init` struct may repeat the initializer it synthesizes.
   The compiler reports "'S' has an explicitly declared fieldwise
   initializer", `duplicate` (#449, `order/type_*fieldwise_repeated*`).
   A cycle of arrays in step 3 or a bad initializer of a struct reached
   through a list comes first (#757, `order/type_757_fieldwise_repeated_*`).
   A bad initializer reached only through a field of the struct type
   itself waits, so the repeat comes first. The repeat also comes before
   later bodies, a missing `main`, two methods of one name and the copy
   initializer. A `TrivialRegisterPassable` struct with a field that is
   not register-passable gets no synthesized initializer, so it reports
   no repeat (`order/type_217_repeated_fw*`).
6. A `TrivialRegisterPassable` struct with a field that is not
   register-passable breaks its trait, `traitConformance`: after the
   structs that its fields resolve in step 2 and the cycles of step 3,
   and before the field named `copy` (#217, `order/type_217_*`). The
   field's struct is register-passable as it declares, without being
   resolved. Neither rule of the trait is part of what resolves before a
   function's origin (#225, `order/type_217_origin_*`).
7. A struct whose values a trait makes copyable, `Copyable`,
   `ImplicitlyCopyable` or `TrivialRegisterPassable`, has the method
   `copy`, so a field named `copy` redefines it, "invalid redefinition of
   'copy'", `duplicate` (#429, `rejected/field_copy_*`). It comes at the
   end of the declaration, after its fields, its initializers, the
   repeat, the list resolution and the cycles, and before its other
   methods and every body; a field named otherwise, and a field `copy`
   of a struct that only moves, is accepted, and `Movable`'s
   `p.copy()` calls the field, which has no `__call__`,
   `missingMethod`.

A cycle that this resolution does not close, such as one with a field
by value, `var p: Pair`, or `struct Pair` with a `__deinit__` and `var
halves: Array[Pair, 2]`, is rejected in step 3, as before: the compiler says
"attempt to resolve a recursive reference to declaration", after the
earlier structs' members.

Two methods of one struct with an identical signature are "redefinition
of function 'm' with identical signature", `duplicate`, reported in step
3 with the struct's members: the compiler checks a name's declarations
together, in the order the names first appear, so a method that repeats
an earlier one of its name is rejected after that earlier declaration's
body and before the names that follow, and before its own body. So they
come after every free function's body and every struct's own declaration,
and the structs are taken in the order of the declarations: an earlier
struct's member or copy initializer comes first, and a later one comes
after them (#360, `order/type_360_*`). An initializer of the same struct
declared before them has its body first, and one declared between them
comes after; a destructor's the same. A struct resolved early through a
field or a free function's signature still reports them at its place,
not at the resolution. A field
and a method of one name are reported in step 2, at the struct's own
declaration, before a cycle of arrays. Two methods with different
signatures are overloads, which the compiler accepts and the subset
leaves out (#417).

A cycle through a list is accepted (D-0006). The pin rejects it in step
2, as it rejects a cycle of arrays, and the fixed compiler accepts it, so
the model goes on there as for a struct resolved already. The suite holds
none of these, since each would be a known disagreement. A field that
closes a cycle is still rejected when it also lies on a cycle with no
list (`rejectedCycle`), though the resolution reached it through a list:
of `A: List[B], Array[B, 1]` and `B: Array[A, 1]`, the error is at `B`'s
field, as on the pin.

Rejected: rejecting at the resolution every field on a cycle with no list
edge (`rejectedCycle`), whether or not the field closes a cycle there,
since the pin reports a cycle with a field by value or a `__deinit__` in
step 3; and resolving a struct's whole declaration from
another's field, which would also report its two methods of one name
there, where the pin does not.

A free function's signature resolves a struct the same way, at the
function's place (#359, `order/type_359_*`): a list or an array of the
struct in a parameter, under any number of lists and arrays, or in the
result, after the parameters, resolves that struct's declaration now. A
`mut`, `var` or `ref` parameter resolves it only through a list or an
array of lists or arrays: on the pin `mut x: List[Pair]` and `var x:
Array[Pair, 1]` leave the cyclic `Pair` to its own place, after `g`'s
body, while `mut x: List[List[Pair]]` resolves it at `g`; an `imm` or an
`out` parameter resolves it through one list. A
parameter of the struct's own type resolves nothing, nor does a type in
the body. The parameters are resolved in their order, then the result, so
of two bad structs the first parameter's comes first, and a parameter's
bad struct comes before the result's. Two `out` parameters are
rejected first; then each parameter is checked whole before the next: its
type, a type that no declaration names being the error at the function,
then a `deinit` convention, then its struct, then a name repeated from an
earlier parameter, `duplicate`. So `def g(deinit x: Nope)` is the unknown
type, `def g(x: List[Pair], deinit y: Int)` and `def g(x: Int, x:
List[Pair])` are `Pair`'s cycle, and `def g(x: Int, x: Int, y: Nope)` is
the duplicate (`order/type_359_*`, and `#guard`s for the messages of
`deinit` and two `out` parameters, which have no class yet). The
resolution comes before the function's body, so
the error of a struct that the signature reaches comes before an error in
the body (`type_359_*`), a repeated destructor's among them, while two
methods of one name stay with the struct's members
(`order/type_360_signature_*`).
