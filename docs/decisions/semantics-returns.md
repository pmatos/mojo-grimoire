# Current decisions: semantics, returns

This page continues [semantics.md](semantics.md#the-static-checker) with
what a return does, the state a function must leave at a return, and the
receiver of a method that declares its `self` `out`. Where the two
disagree, the model follows the compiler.

- `return x` copies the variable `x` implicitly, so it must be implicitly
  copyable, or the program is `implicitCopy`; `return x^` moves it
  (#1592). A variable the function owns is then copied when its copy is a
  bit copy, of a struct that is not register-passable and whose fields need
  no destruction, such as `Int`s, and dies once it is read; of any other
  type, it moves out (the transfers rule, #1594). In a function that
  returns a reference, `return x` only locates `x`, which dies at its last
  use before (#1186). Any other returned place is copied implicitly too.
  In an `__init__`, `return e` initializes `self` with `e` of the struct's
  own type, as `self = e` does: the old `self`, when it holds a value, dies
  at its last use, inside `e` when `e` reads it, and before `e` is made
  otherwise (#673). A place among `e` is copied (or transferred with
  `^`), not moved implicitly.
- At every return, explicit or implicit, a `mut` parameter and the `self`
  of `__init__` must be wholly initialized. Otherwise the program is
  rejected as `uninitializedAtExit`, the class of the compiler's "is
  uninitialized at (the implicit) return from this function" (#52).
- A method that is not `__init__` and declares its `self` `out` has, in
  its body, a `self` of type `None`, as the compiler types it: a field or
  a method of it is `unknownAttribute`, named with the type's name, an
  assignment to it is `typeMismatch`, and a body that never touches it
  leaves it uninitialized, which is `uninitializedUse`. A body that
  writes a field of it therefore reports that field, not the
  declaration, and a `__copyinit__` or `__moveinit__` that returns a
  value reports its body first, as the pin does (#447). Such a method
  returns nothing, otherwise it is `invalidReturn`, and takes no later
  `out` parameter, which is `invalidConvention`: a method has one `out`
  parameter at most, its receiver or its result. A method other than
  `__init__` may take a later `deinit` parameter of the struct's type; one
  of another type is `invalidSelf` (#1019, `rejected/copyinit_*`,
  `rejected/moveinit_*`).

## Error handling

The human chose `raisingCall` on 2026-12-15 (#974). This ends the
interim exclusion under #938. Resolve the callee and its arguments first.
A wrong argument type wins over the effect, while the effect wins over a
mismatch in the destination type. Only the selected declaration counts.
An operator, a subscript, an initializer and a test follow the same rule.
A function value takes its effect from its type.

A protected block with an `except` may call raising functions. The handler
and the optional `else` run in the outer context. A `finally` alone adds
no permission. A named handler binds an error, and a bare `raise` in the
handler propagates the active error. String literals can supply messages
directly or through `Error`. The two-block forms use private heads
`$try`, `$success` and `$finally`, so ordinary scope and shadowing rules
apply to each suite. See the recordings under `tests/conformance/errors/`.

A statement that may raise has two ways out, and a value stays while either
needs it (#1592, #1593). Elaboration first puts a branch after each such
statement for the way of its error (`withEdges`), finds the ends of the values
as for any branch, and then takes the branches out: what ended at the start of
the other side ends right after the statement. So a value that only a handler
reads lives until the last statement on each path that may raise, and not for
the whole protected body. The erased program stays the source, since only drops
were added. The rule and its probes are in
[tests/sweep/raised-ends](../../tests/sweep/raised-ends/README.md).

Rejected: keeping what the handler reads for the whole protected body, and
ending it early after the last raising statement at the top of the body. It
gave the wrong end under nested branches, loops and `try`s, and stopped the
program where a store after a raising call had already ended the old value.

An error in the `else` clause of a `try` is not caught by the handler beside
it. It has a way of its own (`Way.around`), which goes where an error of the
whole `try` does.

A `finally` runs on every way out of its `try`: the normal end, an error, a
`return`, a `break` and a `continue` (#1460). Each way has its own state and
its own destructions in the cleanup, as if the cleanup were written once at
the end of each. So the explicit form of a program holds one copy of the
cleanup for each way that the body can take, and the flow checks visit the
cleanup once for each. The value of a `return` is made first and waits: the
cleanup counts among the later uses of the variable that the `return` names,
and a cleanup that leaves another way destroys the waiting value. The rule
and its probes are in
[tests/sweep/finally](../../tests/sweep/finally/README.md).

Rejected: one cleanup shared by all the ways, with drops that run only when
an error reached it. A `return` and the normal end then need different drops
in the same place too, and a value moved on one way was taken as moved on all.
