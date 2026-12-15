# Current decisions: semantics, the order of struct resolution

This page continues [the order of the type phase](semantics-error-order-types.md#the-order-of-the-type-phase).
The step numbers for the whole program refer to that order. The
numbered list below gives the order within a single struct declaration.

## Resolving a struct's declaration

The compiler resolves a struct's declaration, in step 2, in this order
(#358, `resolveStruct`), probed on the pin (`order/type_358_*`):

1. Its conformances name traits of the prelude; the first name of no such
   trait is `unknownVariable` at the struct, before its fields
   (`rejected/struct_unknown_trait*`, #435). A struct that a field's type
   names, by value, as the elements of a list or an array, or in a
   function type, has its
   conformances checked at that field, in field order and from left to
   right within a function type, even when the struct itself is resolved
   later (`order/type_field_conformance*`,
   #1394). A name that names no type, and a parameter name that repeats
   an earlier one of its function type, are rejected at the same point
   of that walk: each parameter's type before its name, and the
   parameters before the result (`checkTyNames`,
   `order/type_field_fn_repeat_*`). A free function's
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
   When two or more lists or arrays surround a struct, in any
   combination, resolve its declaration as part of this field's type
   (`checkFieldTypes`, #1406, `order/type_1406_*`). This precedes the
   next field's type and conformances, and even an earlier single
   array's element declaration in a `@fieldwise_init` struct. A single
   list or array waits until the next step.
2. Then, field by field, a single list or array of a struct leads to
   its declaration if still needed, immediately or deferred as in
   step 3, ahead of the declarations between the two. So `struct A: var bs: Array[B, 1]`
   reports `B`'s duplicate field before a function declared between
   them. A field of a struct type resolves nothing, except in step 3.
   For either register trait, with or without `@fieldwise_init`, check
   the field against the trait here, after resolving its list or array
   element even with a declared destructor, before the next field
   (#1402, `order/type_1402_*`). A direct struct field needs only its
   declared traits, so a mismatch comes before its duplicate field.
   The first mismatch is `traitConformance`, before a repeated fieldwise
   initializer or a field named `copy`. Like the destructor rule, this
   comes after a function's origin (#225, `order/type_217_origin_*`).
3. A struct that declares no destructor, `__deinit__` or its older name
   `__del__` (#364), gets one synthesized, and a `@fieldwise_init` struct
   that synthesizes its initializer, one that declares no initializer
   repeating it and has passed the register checks,
   needs each such field's type to move. A struct waits for every struct
   that its fields reach when it synthesizes a fieldwise initializer or
   is register-passable, `TrivialRegisterPassable` or `RegisterPassable`,
   for the struct that a field of lists or arrays of lists or arrays
   reaches (`checkFieldTypes`, #1394, #1406), and always for a struct that its
   initializer parameter reaches. The struct reached waits in turn for
   every struct that waits for the one that reached it. A struct that does
   not wait for what its fields reach goes on to those structs only after
   its own checks (step 6 and the repeat below), together. A struct is
   free when nothing waits for it and it is not resolved early as the
   first of a group, below. A free struct resolves them at once, in field
   order, each free. Any other struct puts them at the back of a queue as
   one group, and a group skips its structs resolved by the time it is
   taken. A free struct that neither synthesizes a fieldwise initializer
   nor is register-passable first takes, after its own checks and before
   its fields' structs, each group queued so far: it resolves the group's
   first struct early, not free, and holds the rest back
   (`order/type_queue_after_init_*`). A free struct ends by taking groups
   until the queue is empty, resolving each group's first struct free and
   putting the rest back at the end of the queue (`order/type_queue_group_*`,
   `rejected/fieldwise_cycle_deferred`). Last it resolves the rests it held
   back, the last held first, each whole, in order and free
   (`order/type_queue_held_*`).
   Once every list or array field
   has resolved what it reaches, the fields are taken again in order
   (`order/type_fieldwise_*`). A field by value of a struct that is not
   register-passable resolves that struct then, in a `@fieldwise_init`
   struct, which waits for it. If that field leads back to a struct
   still resolving an initializer parameter, the initializer is entered
   again. For example, when `A.__init__` takes `List[B]` and fieldwise
   `B` holds an `A`, the error is `recursiveStruct` at `A.__init__`,
   before a later body. Each wait records how it arose, so the same
   rule applies through intermediate structs but not when `A` reached
   `B` through a field or the work was deferred (#1407,
   `order/type_1407_*`, `rejected/fieldwise_value_init`).
   An array leading without a list back to its own struct or to a
   struct that waits for it cannot move,
   and a `@fieldwise_init` struct rejects it there: "cannot
   synthesize fieldwise init because field 'halves' has non-copyable and
   non-movable type 'Array[Pair, Int(2)]'", `recursiveStruct`
   (`rejected/fieldwise_cycle_*`).
   So `@fieldwise_init struct Pair: var halves: Array[Pair, 2]` comes
   before an earlier struct's field that cannot be copied, which the type
   phase reports in its step 3, and of `@fieldwise_init` structs
   `A: Array[B, 1]` and `B: Array[A, 1]` the error is at `B`'s field,
   also when `A` reaches `B` through a list. Without `@fieldwise_init`,
   the cycle is rejected after the struct's members (below), and so is a
   cycle of fields closed by a direct struct field.
   The nightly 1.3.0.dev2026111905 rejected every such field of a struct
   with a synthesized destructor here, as non-'Deinitable', and some
   fields through a list too, a compiler bug (D-0006) that the nightly
   1.4.0.dev2026121305 fixes.
4. A non-register-passable struct that declares a destructor and does not synthesize a
   fieldwise initializer goes on only through a field of lists or arrays
   of lists or arrays, such as `Array[Array[B, 1], 1]`.
5. Once the fields have resolved the structs they reach, no `__init__`
   of a `@fieldwise_init` struct may repeat the initializer it synthesizes.
   The compiler reports "'S' has an explicitly declared fieldwise
   initializer", `duplicate` (#449, `order/type_*fieldwise_repeated*`).
   A struct that repeats it does not wait for its fields' structs, so a
   bad initializer of a struct reached through a list or an array comes
   after the repeat (#757, `order/type_757_fieldwise_repeated_*`), and
   comes first only when the struct reaches it earlier: through nested
   lists or arrays, as a register-passable struct, or through a parameter
   of one of its initializers. A struct that repeats
   the initializer synthesizes none, so none of its fields is rejected in
   step 3.
   A bad initializer reached only through a field of the struct type
   itself waits, so the repeat comes first. The repeat also comes before
   later bodies, a missing `main`, two methods of one name and the copy
   initializer. A register trait mismatch already rejected the struct
   in step 2 (`order/type_217_repeated_fw*`).
6. A struct whose values a trait makes copyable, `Copyable`,
   `ImplicitlyCopyable` or `TrivialRegisterPassable`, has the method
   `copy`, so a field named `copy` redefines it, "invalid redefinition of
   'copy'", `duplicate` (#429, `rejected/field_copy_*`). It comes at the
   end of the declaration, after its fields, its initializers, the
   repeat, the list resolution and the cycles, and before its other
   methods and every body; a field named otherwise, and a field `copy`
   of a struct that only moves, is accepted, and `Movable`'s
   `p.copy()` calls the field, which has no `__call__`,
   `missingMethod`.

A cycle that this resolution does not reject, such as one with a field
by value, `var p: Pair`, or `struct Pair: var halves: Array[Pair, 2]`
without `@fieldwise_init`, is rejected after the struct's members: the
compiler says "attempt to resolve a recursive reference to declaration",
after the free functions' bodies and the earlier structs' members.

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

A cycle of fields through a list is accepted unless an array field of a
struct synthesizing a fieldwise initializer closes it without a list
back to a waiting struct. For example, of `@fieldwise_init` structs
`A: List[B], Array[B, 1]` and `B: Array[A, 1]`, the error is at `B`'s
field.

Rejected: rejecting at the resolution every field on a cycle with no list
edge (`cycleThrough`), whether or not the field closes a cycle there,
since the compiler reports a cycle with a field by value, or without
`@fieldwise_init`, after the members; and resolving a struct's whole
declaration from another's field, which would also report its two
methods of one name there, where the compiler does not.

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
