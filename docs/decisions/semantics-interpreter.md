# Current decisions: semantics, elaboration and the interpreter

This page continues [semantics.md](semantics.md) with the choices for
elaboration, which makes destruction explicit, and for the interpreter,
which runs the elaborated program.

## ASAP elaboration

Elaboration, `MojoGrimoire.Elab`, makes Mojo's destruction points explicit.
Erasing the inserted drops and temporary bindings recovers the original
program up to the same erasure (`stripProgram_elabProgram`). A `drop`
requires a value. On a branch or loop edge where the slot may be empty,
`dropIfPresent` first checks whether that path left a value to destroy
(#31). The interpreter also destroys what a function still owns at return.
The compiler's recorded results pin the observable order (#25).

Rechecking the elaboration also checks the hidden cells that keep temporary
reference origins alive (#38). Filling one requires empty owned storage of
the value's type. A cleanup inside an expression releases it. For `and`
and `or`, the checker accounts for the path that skips the right operand,
where its temporaries were never filled.

- A value dies right after its last use, which may be inside a statement:
  right after a nested operation reads it, when the operation takes it by
  value (a `var` argument, an `Int` or `Bool` passed `read`, an operator's
  operand), and right after the operation is done when it takes it by
  reference. The core calculus marks these points with `withDrops`. A
  value last used by the statement itself, by `print` or by the operation
  at the top of the statement, dies right after the statement, since the
  compiler destroys a discarded result first; a parameter last used by
  the operation at the top dies once the operation is done, as one nested
  deeper does (#407), unless a reference that the operation returns may
  point into it: the statement reads that reference first, so the
  parameter dies with the statement's other values. A value never used dies
  right after its definition. A `ref` binding is not a use of the place it
  binds: a binding that no later statement uses leaves the place to die at
  its previous last use, as the compiler does (#523). A place reached
  through an element of a list or an array is read by the subscript that
  locates it, and a place reached through `p^.f` reads `p`, so the value
  the place starts from dies after the binding, and so does a temporary
  that the binding's expression made. A use of the reference, if
  there is one, keeps the place alive to that use. A value moved away with
  `^` is not destroyed there, nor one that `p^.m(…)` gives to a method
  that takes `var self`.
- `_ = e` evaluates `e` and discards its value (#250). The compiler
  destroys that value after what the operation at the top of `e` last
  uses, so that operation destroys those values itself, as a nested one
  does, and the discarded value dies after them. A place, `p^` included, and a call that returns a reference
  are only located: nothing is copied, moved or destroyed but what dies
  there.
- A branch of an `if` that does not use a value the other branch uses
  destroys it first. A value a loop uses dies after the loop. A value
  that a `while` body assigns and only the loop test reads dies once,
  after the test's last read of it; the pin destroys it twice, a compiler
  bug (#398, [D-0015](../conformance/decision-log-d0015.md), provisional).
- A `var` parameter that the body never uses dies before the body runs.
- A `mut` parameter, `self` in a `mut self` method among them, is the
  caller's: the function never destroys its value, which lives at every
  `return` and at the end of the body, unless an assignment replaces the
  whole of it. Its old value then dies at its last use, as a local
  variable's does: inside the assigned expression, right after an earlier
  statement, at the start of a branch or of a loop's body, or before the
  body runs when the body assigns it before reading it (#251). A
  `return` of a call whose reference may point into it does not destroy
  it.
- Inside `__deinit__`, each field of `self` dies on its own, after its own
  last use, and a field never used dies before the body runs. The human
  ruled on 2026-11-15 that the model gets this right from the start.
- Only values of struct type are dropped. Values destroyed at the same
  point die as the compiler destroys them: the parameters first, then the
  values that a call made, then the local variables, each the last
  declared first; the fields of `self` in `__deinit__` in their order;
  values read by value in the order they are read. A parameter is a `var`
  or `mut` parameter, `self` in a `var self` or `mut self` method, the
  `var` and `mut` parameters dying the last declared first, or a field of
  `self` in `__deinit__`, wherever its value came from: one assigned again, or
  moved out and back, is still one, and a local variable that a parameter
  was moved into is not (#407). So with `p` a `var` parameter,
  `print(p < S(5))` destroys `p` and then `S(5)`, and with `p` a local
  variable, `S(5)` and then `p`; `g(p, l, S(5))` with `l` a local destroys
  `p`, `S(5)`, `l`.
- The values that a call made die the last made first (#199). They are
  the temporaries that it borrows, made as its arguments are evaluated,
  left to right; the hidden variables of the temporary origin arguments
  (#80) made in its arguments whose last use is the call, each made before
  its argument's own temporary; the temporaries of the subscripts read late
  among its arguments (#191), made after all of these, when their getters
  are called; and, at the top of an expression statement, the value it
  returns, made last. So `g(S(1), S(2), S(3))` destroys `S(3)`, `S(2)`,
  `S(1)`; `g(S(1), same(S(2)), S(3))` the same; `g(S(1), b[2], S(3))`,
  with `b[2]` read late, destroys `b[2]`'s temporary, `S(3)`, `S(1)`; and
  the statement `join(S(1), S(2))` destroys its result, `S(2)`, `S(1)`.
  This holds for operators, constructions and method calls, at the top
  of every statement and inside `print`, list literals, `and` and `or`,
  at the default level and at `-O0`. A hidden variable made in an
  earlier statement, for a `ref` binding, is a local variable: it dies
  after the call's temporaries. `_ = e` keeps its value until the call's
  temporaries are gone (#250).
- A `return` gets no drops of its own: its value is elaborated, and the
  interpreter destroys what remains after evaluating it. In an `__init__`,
  `return e` initializes `self` (#437): when `e` does not read `self`, the
  value in `self`, when it holds one, is destroyed first, and `e` is then
  evaluated and stored in `self`, as the pin records. When `e` reads
  `self`, `e` is evaluated first, so that it sees the value `self` held,
  and the old `self` is destroyed after it, before its value is stored.
  `e` reads `self` through a `ref` binding that aliases it (`ref r =
  self`, `ref r = self.n`) too, and the model carries those aliases
  through the body. The compiler places that destruction after the last
  use of `self` inside `e`; a print from the rest of `e` can therefore
  come in another order than the model gives it (#673).

## The interpreter

The interpreter, `MojoGrimoire.Interp`, runs an elaborated program with
fuel (#21). Its outcome is the class of error that rejects the program, or
the lines printed and how the run ends. These choices were confirmed or
corrected against the compiler's recorded results (#25):

- `Int` is 64-bit and wraps around on overflow. `//` rounds toward
  negative infinity and `%` takes the sign of the divisor. Both give 0 for
  a zero divisor, as Mojo's standard library defines them.
- An index out of bounds stops the run with an error. A negative index
  is out of bounds: Mojo's `List` does not count from the end.
- An operand that is a place passed by value, an argument, an operator's
  operand, a list element or a printed value, is located in order but read
  only once every operand of its operation has been evaluated, as the
  compiler does: `f(a.id, g(a))` sees what `g` did to `a`. So is an
  operand that is a call returning a reference (#76): `print(pick(a, b,
  True), bump(a))` sees what `bump` did to `a`. A literal operand is located the same way but built only when read,
  so its element places die then, and a call's literal argument is
  built when the call reads its arguments (#315):
  `print([x], bump(x))` prints `[2] 2`. The operand of a unary
  operator, of `and` and of `or` is read at once, as the compiler does. An
  `Int`, a `Bool` or a `TrivialRegisterPassable` struct passed to a `read`
  parameter, or as a `read` receiver, is passed by value (#217).
- A `var self` receiver `q^` and a `var` argument `x^` are moved after
  the arguments' late getters have been called, and after the other
  operands have been read, not with the copies into `var` parameters: the
  callee sees the getters' changes, and `q` or `x` is left blank only
  then (#572). A `read`, `ref` or `ref self` position borrows the
  transfer instead, so the place stays live.
- The built-in, no-argument `copy` accepts either spelling in core terms
  (#630). Evaluation treats the method form as an explicit copy: it
  reads the initialized receiver once, including its elements, before
  running surrounding drops. A declared struct method named `copy`
  keeps its own behavior.
- `print` writes its values separated by spaces: an `Int` in decimal, a
  `Bool` as `True` or `False`, and a list or an array as `[1, 2]`, its
  elements written so and separated by `, `, `[]` when it is empty (#41).
- A struct without a `__deinit__` has its fields destroyed in declaration
  order, and a list its elements in index order. A variable of struct type
  declared without a value holds the blank of its type, the struct with
  no field assigned, and a value taken out of a place leaves its blank:
  so its fields can be assigned one by one. Reading or printing a value
  requires it to be initialized. A read through a reference to a destroyed
  value gets `stuck` at the read, and a second destruction gets `stuck`
  too (#31). An assignment through a `ref` binding checks its referent
  before evaluating the new value, since evaluation itself may destroy
  the old value during in-place construction. Cleanup at scope exit
  destroys only what the scope still owns. For example, when one branch
  moves a local away, cleanup destroys it only on the other branch. The checker rejects a struct that
  would reach destruction partly built (#51, D-0003).
- A temporary passed to a borrowing parameter is destroyed right after the
  call, after the parameters and before the local variables whose last use
  the call is (#407); the unused result of an expression statement is
  destroyed at once, before the call's temporaries (#199).
  A temporary origin argument of a call that returns a reference can
  outlive the call. Its location stays live for the reference's last use,
  including when it holds a scalar (#31, #80,
  [semantics-references.md](semantics-references.md#references)).
- An assignment evaluates the indices of its place first, outermost
  first, and stops at an index out of bounds, as the compiler does
  (#205). It then evaluates its value, locates the element in the list as
  the value left it (D-0002), and destroys the old value after storing the
  new one, unless elaboration destroyed it first. Through a whole `ref`
  binding, `r = f(…)`, where `f` is a function, a method or an initializer that
  builds a dropped value, and `e` reads by reference no place that `r`
  may point into, nor a place that holds one,
  the old value dies once `e`'s operands are read, before it runs, the
  last of what dies then: the compiler builds the new value in place
  (#251, #444). A place overlaps another when it is the other, a part of
  it, or a place that holds it, unless a field name tells them apart at
  the same depth; elements are compared by their place, not their index,
  since two indices may agree at run time. So `ref f = p.a` then
  `f = g(p.b)` builds in place, while `f = g(p.a)`, `f = g(p)` and
  `ref f = l[0]` then `f = g(l[1])` leave the old value to the store. A
  list literal, `p^`, a call that returns a reference, a copy `q.copy()`
  and a value that is no call leave it to the store. When the operation at
  the top of the value reads the old value where it is, not copied into a
  `var` parameter, the compiler destroys it with the values
  that the operation last uses (#252): a whole variable's in its place
  among them, as the last use of the variable, and the new value, if
  nothing reads it, after them all; a field's in the place of its
  variable; an element's, or what a `ref` binding points to, at the
  store, after them all. Those before it die before the store. An
  assignment into an `Int`'s element
  locates the `Int` and evaluates the index first, and reads the index after the value (#127). The
  checker checks the indices before the value too, so the value sees what
  an index moves out or changes, then that the place may be changed
  (#174). An index's error of a later pass than typing waits for the
  value's errors of earlier passes (#280).
- `return` evaluates its value, then destroys what the function still
  owns, in declaration order. In an `__init__`, a `return e` destroys the
  value in `self` if it holds one, before it evaluates `e`, and `e` becomes
  `self`; a bare `return` leaves `self` as it is.

The store never reuses a location (`Interp/Machine.lean`): every by-value parameter,
declaration and temporary keeps its cell for the rest of the run. This is
a cost in time and memory, not a difference in results, and was not
checked against the compiler. One case is known (#210): a struct
temporary on the left of `and` or `or`, as in `mk(i) and …`, gets one
more cell each time it is evaluated, besides the cells of the calls that
build it, so a million such tests keep at least a million more cells. The
human ruled on 2026-11-30 to keep the rule rather than free the cell.

## The depth of calls

The interpreter runs a Mojo call as nested calls of its own Lean
functions, on the native stack of its executable. The Lean runtime runs
`main` on a thread with a stack of 1 GiB, unless `LEAN_STACK_SIZE_KB` says
otherwise; `ulimit -s` does not change it. A recursion deep enough
overflows that stack, and the executable aborts with "Stack overflow
detected. Aborting." (#246). The human ruled on 2026-11-30 to cap the
depth of calls below that limit, so that such a run stops with
`outOfFuel`, a defined result; an interpreter that does not use the native
stack was the rejected alternative.

- Each step of evaluation that holds the native stack while the steps
  inside it run takes levels of the depth of calls for as long as it
  runs (`nested`): a function body, a statement, an expression, the value
  of an operand, a call, the arguments of a call and a place being
  located take one; `and` and `or` and a getter read late take two, a
  value being destroyed three, and an `if` or a `while` one more for the
  block it runs, as those steps hold more stack. The levels taken are so
  those of the steps under way, on the path to what runs now: a deep
  `elif` chain, a call deep in a sum, in another statement or in nested
  `if`s, or anything else that has ended before a recursive call adds
  nothing to it. A `return` gives back the levels of the steps it leaves
  where its body catches it. The iterations of a `while` and the
  statements of a block, run in turn, hold no stack of their own and take
  nothing, and the arguments of a call are evaluated one after the other,
  so one after many others takes no more than the first. A run stops with
  `outOfFuel` when the steps under way would take more than `maxDepth`,
  2,700,000 levels.
- The calibration of the path-based evaluator from `0d06541` checked the cap by bisecting `LEAN_STACK_SIZE_KB` for the runaway
  form of 153 shapes: those of the first calibration (a plain
  function, a method, an `__init__` that builds its own struct, mutual
  recursion, twelve arguments, lists, a `__deinit__` in each frame, the
  call nested 10 to 100 deep in arithmetic, call and method arguments,
  struct constructions, `and`, negation, indices, `if`s and `while`s, the
  last of 10 to 200 arguments, of 300 list elements or values printed, a
  `__deinit__` that discards what a call returns) and those of two
  independent reviews (left-nested `and` and `or` chains up to 1,000
  deep, getters, setters, `var` parameters, `__deinit__` recursion, list
  nesting, `elif` and `if` chains around the recursive call). The
  tightest measured cases used 481 MiB, a margin of 2.13 at the default 1 GiB: the call
  nested 50 deep in `g(S(…))` whose `S` has an `__init__`, and nested 100
  deep in a chain of struct comparisons; a plain recursion needs 359 MiB,
  2.86. None overflows at 1 GiB, and five more shapes, too slow to
  bisect, stop with `outOfFuel` there. The guarantee holds for the
  runtime's default stack: below about 485 MiB set with
  `LEAN_STACK_SIZE_KB`, or with `LEAN_MAIN_USE_THREAD=0`, which runs
  `main` on the process stack, a runaway recursion can overflow first.
- On December 3 the human retained the roughly 10% limit on earlier
  termination relative to `9f35541` (#246). An owned argument records
  its value or reference directly in its pending copy. Places and late
  getters keep their delayed loads. Evaluating arguments in order releases
  each argument's native frame before the next, while preserving the fuel
  spent on each argument and on the first test of a loop.
- On the final build, all 151 terminating workload families with a measured
  baseline completed at least 90% of their previous depth. The largest
  observed reduction was at most 9.77%: two cases completed 4,444 calls
  against a previous 4,925. On the default 1,024 MiB stack, the largest
  measured footprint was 477.95 MiB, a 2.14× margin, in a nested-list
  program at depth 17,528. Extending the measurements to the modeled
  ceilings gave a maximum estimate of 478.07 MiB. In 150 families the
  measurement reached within 0.75% of the modeled ceiling. The remaining
  case, an indexed setter whose running time grows exponentially, completed
  its full historical depth of 20 in 131 seconds and used 756 KiB there.
  These measurements cover the tested workloads on this host. Four further
  index cases ran at shallow depths, and twelve templates lacked a verified
  large-depth baseline.
- Taking and giving back levels is a step of its own at each step of
  evaluation, and costs time where steps are many and short: a million
  calls of a function that returns at once take 1.7 times as long as
  before the cap, and a body of 1,000 statements run in full 1.4 times.
  A call costs nothing for the statements its body skips.
- A plain recursion so stops after 337,499 calls, and one whose call is
  nested deeper in its statement after fewer: a recursion with a 300-term
  sum, a 300-way `elif` chain, a call deep in nested `if`s or a 250-argument
  call beside the recursive call stops where a plain one does. A program
  that the compiler finishes with deeper calls ends with `outOfFuel` in
  the model; the ruling accepts this. The pinned compiler, with an 8 MiB
  stack, finishes an `__init__` that recurses 400,000 deep, and turns a
  plain recursion into a loop.
- A runaway recursion that holds many values in each frame, such as 300
  owned locals, can exhaust memory before the cap: under an 8 GB address
  limit the runtime then aborts with "INTERNAL PANIC: out of memory"
  (exit 1). The model before the cap does the same.
- The compiler's own overflow: an `__init__` that builds its own struct
  without end dies by `SIGSEGV`, with an LLVM stack trace on standard
  error and nothing printed, at `-O0` and at the default level; a plain
  `return f(n + 1) + 1` dies so at `-O0` and runs without end at the
  default level, which makes it a loop. The human ruled on 2026-12-02
  (#425) that a program whose compiled binary overflows its stack is left
  out of the suite and the gate, and is not recorded: whether and where it
  overflows depends on `ulimit -s` and on the optimization level, not on
  the program alone, so no outcome of it is the compiler's. Recording it
  as a run-time failure that agrees with `outOfFuel` was the rejected
  alternative.
