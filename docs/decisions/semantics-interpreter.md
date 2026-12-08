# Current decisions: semantics, elaboration and the interpreter

This page continues [semantics.md](semantics.md) with the choices for the
interpreter, which runs the elaborated program; elaboration is on
[semantics-elaboration.md](semantics-elaboration.md).

## ASAP elaboration

Elaboration is on [semantics-elaboration.md](semantics-elaboration.md).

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
  binding, `r = f(…)`, where `f` is a function, a method or an
  initializer that returns a value, not a reference, and takes no value
  that `r` may point into by reference, the old value dies once `f`'s
  operands are read, before `f` runs, the last of what dies then: the
  compiler builds the new value in place (#251). A list literal, `p^`,
  and a call that returns a reference or takes the old value by
  reference leave it to the store. When the operation at the top of the
  value reads the old value where it is, not copied into a `var`
  parameter, the compiler destroys it with the values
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
  `self`; a bare `return` leaves `self` as it is. In a function or a method
  whose `out` parameter other than `self` is the result (#448), the caller
  gives it no argument: the call binds it to a fresh cell of its type,
  which the body fills, and the call reads that cell once the body returns.
  `return e` initializes the cell with `e` as the assignment to the
  parameter does, destroying the replaced value first; a bare `return`,
  or falling off the end, leaves the cell as it is, and one left without a
  value is a use of an uninitialized value (`uninitializedUse`), not one
  uninitialized at exit. The function never destroys the result:
  its value is the call's.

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
