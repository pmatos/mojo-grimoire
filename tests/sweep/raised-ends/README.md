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

1. **What only the error needed dies as the last operation that may raise
   returns**, after the temporaries of that call and what the call itself used
   last. So it dies before everything that the statement does later: operands
   evaluated after the call, its other temporaries, a result that nothing uses,
   and the store (`la_*`, `bd_cond_*`, `bd_prints_*`). When `w = give(…)`
   stores a value that nothing reads, the new value dies after them (`sv_*`).
   If the new value is part of a variable that dies there too, that variable
   dies last (`sv_part_in_dying`).
   - A value that another part of the statement uses, or that the call's result
     refers into, stays for that.
   - When a value needed for the error alone meets a call that cannot raise
     itself, but whose operands may, it dies before that call runs, once the
     operands are there. The old value of a field is one of these, also when the
     call reads another field of the same variable (`tn_*`). A call that reads
     the old value itself keeps it until it returns.
   - In `a and f()` and `a or f()` the values die in `f` when it is called, and
     after the whole operation when it is not.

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
   among them, in its variable's place (`or_*`). That holds for a field of a
   variable too, but the values that the call used last die before all of these.
   The old value of an element, or of what a reference refers to, dies after all
   of them, at the store (`pt_*`, `or_old_part`). With no `try` the order is the
   same.

8. **Names of one pattern.** The names of `var v, w = …` die in the reverse
   order of the text where they end at one point, as variables declared one by
   one do, with an error or without (`pattern_*`, `pb_*`). They get their
   elements in another order: first the names that the statements after the
   pattern read themselves, then those read only in a branch or a loop (`pa_if3w`,
   `pb_three_*`). A condition that chooses between two places reads both
   (`pb_ra*`, `pc_pat`).

9. **What the arguments made dies when a later one raises**, the last made
   first: values given to a parameter, values that a call read and that wait for the end of the
   statement, and the elements of a literal that is not built yet, in one
   order. So `mk(2)` dies before `mk(1)` in `f(mk(1), same(mk(2)), num())` when
   `num` raises. The arguments of `print` and `String`, the values of a t-string,
   of a literal and of a constructor follow the same rule (`th_*`, `te_*`,
   `tl_*`). When none raises, `print` destroys what its arguments made in that
   order too (`te_printok`).

## Probes

All print from `__deinit__`, from each call and from each handler. `P` holds
two values of `T`; `may`, `see`, `give` and `eat` raise when their number is
negative. Each program runs once for every call that may raise, and once with
none.

- `raised_ends_*`: one program for each part of the rule. `el_*` are three
  with an `else` clause.
- `raised_bodies_*`: every pair of what a protected body does and what the
  handler or the cleanup does with the same variable, `bd_*`.
- `last_raise_*`: where in a statement the values end, `la_*`: the call that
  may raise as an argument, an operand, a receiver, an index, a condition or a
  returned value, with other parts before and after it, and the old values of
  variables, fields, elements and references.
- `raised_parts`: assignments to a part of what a call that may raise gives,
  and two to a whole variable beside them, `pt_*`.
- `raised_patterns`: values named by a pattern, `var v, w = …`, with uses on
  one path only, `pattern_*`.
- `pattern_names_1`: the same with moves printed, and every choice of
  which names a branch reads, `pa_*`, `pb_*` and `pc_*`.
- `made_values_*`: calls, prints and literals whose later argument raises, with
  values made by the earlier ones, `th_*`, `te_*` and `tl_*`.
- `operand_turns_*`: assignments of a call that cannot raise, with a constant
  among its operands, which is read after the others, `tn_*`.
- `random_raised_*`: functions made at random, with nested `try`s, loops,
  branches and `finally`s, `rn_*`. The programs were chosen for having two
  `try`s or more and at least three runs.
- `random_else_*`: the same with `else` clauses, `re_*`, chosen for a statement
  in the clause that may raise inside another `try`.

## Status

The model agrees with every probe but five. In `la_de_top_unread` (#1592),
`var x = give(n)`, where values that only the handler needed die after `give`
and nothing uses `x`, moves the value into `x` once more than the model does.
A `for var` loop over an array of its own
moves each element once more in the compiler, a likely bug
(`pa_for`, #177). In a `print` as a statement, a value that a call read dies after those that other
arguments gave, not in the order of their making (`te_printok`, `tl_okh3`, `tl_okh6`, #1592).

Functions made at random, 2,280 runs in all with no `else`, and 1,080 more
with `else` clauses, were compared before rule 7 was settled. The runs that
differed had the same lines in another order, by that rule.
