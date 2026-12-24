# Feature: where values end around a statement that may raise

Probes of #1592 and #1593 in the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
They ask where each value dies when a statement may raise: before that
statement, right after it, on the way to the handler or the cleanup, or in
it. The rule builds on when a value is destroyed
([destruction](../destruction/README.md)), on the error as a path out
([raising](../raising/README.md)) and on the ways through a `finally`
([finally](../finally/README.md)).

## Rule

A statement that may raise has two ways out: on to the next statement, and
along its error, to the handler, to the cleanup or out of the function. A
value stays while either way needs it. The rest follows:

1. **What only the error needed dies right after the statement**, before
   the value that the statement stores. So when `w = give(…)` stores a value
   that nothing reads, first die the values that only the way of the error
   still needed, and then the new value (`sv_*`). If the new value is part of
   a variable that dies there too, that variable dies last
   (`sv_part_in_dying`). Where the call that may raise is only a part of the
   statement, they die right after that call: before the rest of the statement
   runs, and before its temporaries (`bd_cond_*`, `bd_prints_*`).

2. **Only statements that raise keep a value for the handler.** What the
   handler reads lives until the last such statement on each path, not to the
   end of the protected body, and not at all when no error reaches the
   handler (`kp_handler_only*`, `pr_unreached_handlers`). The error keeps what
   is live where the handler starts. What only the code after the `try` reads
   is not among it when the handler assigns it first
   (`kp_part_replaced_by_handler`).

3. **A value from the body dies before the handler.** One that the body
   assigned, and that is still there when a call raises, dies as the handler
   or the cleanup starts, unless that reads it (`gn_*`).

4. **An assignment in the body of a `try` counts as one on every path.** The
   value that it replaces, or the part, dies at its own last use, before the
   `try` when nothing in the body reads it (`pr_assign`, `pr_try`,
   `pr_try_then_raise`). The body and the cleanup of a `finally` both count
   (`pr_finally_body`). A branch of an `if` counts only when both branches
   assign (`pr_if_*`). When a statement before the assignment may raise and
   the handler or the code after it reads the old value, that keeps it, by
   the rule above.

5. **An assignment that raises stores nothing.** In `u = give(…)` the old
   value of `u` stays for the way of the error, and dies right after the call
   on the other way, before the new value is stored (`st_*`).

6. **Whole or in parts.** A variable whose part was assigned dies whole when
   the variable as a whole ends at one place on both ways. The way into a
   handler or a cleanup starts at the statements that raise, so those decide
   whether a part is still held, and not the `try` as a whole (`kp_part_*`,
   `kp_whole_replaced_in_body`).

7. **Several at one point.** The values that end after one such statement die
   in the reverse order of their declaration, the old value of an assignment
   among them, in its variable's place (`or_*`).
   When the assignment is to a part, that is a field, an element or what a
   reference refers to, the old value of the part dies after all of them,
   wherever the whole was declared (`pt_*`, `or_old_part`). With no `try`
   the order is the same.

## Probes

All print from `__deinit__`, from each call and from each handler. `P` holds
two values of `T`; `may`, `see`, `give` and `eat` raise when their number is
negative. Each program runs once for every call that may raise, and once with
none.

- `raised_ends_*`: one program for each part of the rule. `el_*` are three
  with an `else` clause.
- `raised_bodies_*`: every pair of what a protected body does and what the
  handler or the cleanup does with the same variable, `bd_*`.
- `raised_parts`: assignments to a part of what a call that may raise gives,
  and two to a whole variable beside them, `pt_*`.
- `raised_patterns`: values named by a pattern, `var v, w = …`, with uses on
  one path only, `pattern_*`.
- `random_raised_*`: functions made at random, with nested `try`s, loops,
  branches and `finally`s, `rn_*`. The programs were chosen for having two
  `try`s or more and at least three runs.
- `random_else_*`: the same with `else` clauses, `re_*`, chosen for a statement
  in the clause that may raise inside another `try`.

## Status

The model follows the rule, but for three gaps (`behind.json`, #1593):

- Rule 7: in `u = give(…)` the old value of `u` dies before the other values
  that end there, not in its variable's place (`or_*`, `rn_*`), nor
  after all of them for a part that the statement itself or a handler reads
  (`pt_read_by_call`, `or_old_part`).
- Rule 1: where the call that may raise is a part of a statement, as in
  `print("g", give(n).n)`, what only the error needed dies after the whole
  statement and its temporaries (`bd_*`).
- Values named by a pattern die on the error's path in the opposite order of
  the names, as declared variables do, but the model has the other order when
  one is read on only one path later (`pattern_conditional`, `pattern_branch`,
  `pattern_three`; found by generated programs). It has it without an error
  too, on the path that reads none of them (`pattern_if`).

Functions made at random, 2,280 runs in all with no `else`, agree but for 69,
and those have the same lines in another order: the first gap. So do 20 of 1,080
more functions with `else` clauses, and the rest agree.
