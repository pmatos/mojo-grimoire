# The scalar fragment

Theorem `soundScalarMain` proves `SoundOnSource ScalarMain` (#32).
It applies to every accepted source program consisting only of a parameterless main over
`Int` and `Bool`, including nested declarations, assignments, arithmetic and
comparisons, short-circuit logic, print, branches and while loops. The
stronger `runScalarMain` allows every interpreter stack depth as well as
every amount of fuel. The second step of #33 added call statements with
no arguments to the scalar grammar, so `ScalarMain` also admits a `main`
that calls itself, and the third step added `return`, which in a
`main` has no value, and calls inside expressions; it follows from
[programs of scalar functions](scalar-functions.md).

The first part of #32 defines the scalar grammar and proves the empty
main case of the statement. In a frame that agrees with the checker, the
evaluator reads a live initialized scalar variable at its checked type or
exhausts its fuel or depth budget. A branch join can mark a variable as
possibly uninitialized even when the branch actually taken assigned it.
Such a scalar holds either its typed value or a blank. A field of a
partly built struct retains storage of its declared type. An alias holds
no storage of its own, so its empty held-parts list says nothing about
whether its target is initialized. Each owned local has a separate root
cell in the store, so a scalar assignment updates its own cell.
In a source frame containing only owned scalar locals, a successful flow check
of a scalar expression gives a typing derivation at its returned type
and preserves the entire frame. This covers both reference modes and the
integer-literal overload's right operand. Conditions require a Boolean,
print arguments have a scalar type, and an initializer has its declared
target type.
The checker visits both arms of a branch. Its loop head can require a
second body check, whose assignment effects reestablish the same frame
for every later iteration. Execution starts from the actual successful
flow check of main and includes destruction of its final owned locals.
Elaboration preserves the entire scalar source syntax. Every declaration
uses an ordinary name and scalar type, so it requires no hidden
ownership slot (`elabProgram_scalar_source`).
