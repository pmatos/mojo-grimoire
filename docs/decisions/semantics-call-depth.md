# Current decisions: semantics, the depth of calls

This page continues [semantics-interpreter.md](semantics-interpreter.md) with
the depth of calls.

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
