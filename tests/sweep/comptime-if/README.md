# Feature: compile-time control flow

A feature of the rule loop (#1814)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
statements `comptime if`, `comptime for` and `comptime assert`, and the
conditions that count as known when a function is checked. The rule of the
whole feature starts in [comptime](../comptime/README.md): compile-time code
does what the same code would do at run time.

## Rule

1. **`comptime if`** takes any condition that `if` takes, computed as a
   constant (`if_*_cond*`). Every branch is checked for types and names, also
   the one not chosen (`if_dead_type_err`, `if_dead_unknown`). A value that is
   no `Bool` counts as `Bool(c)` gives: a text, a list, an `Optional`, a number or a
   struct with `__bool__`. A tuple, an array, `None` and `[1]` have no such value,
   which is `missingMethod`, and `[]` is `invalidType`. `not`, `and`, `or` and
   `comptime assert` take the same (`cd_*`). Only the
   chosen one runs and is reached (`if_dead_call_inst`). A branch is a scope
   (`if_scope*`).
2. **Paths through a function** (whether a variable is initialized or moved,
   whether a `return` is missing) are checked on the function, not on its
   copies. So the condition may go either way, as for a run-time `if`, unless
   it is *known* (point 6): `comptime if b: return 1` with nothing after it
   is `missingReturn`, even when every caller passes `True`
   (`if_param_move*`, `if_init_branch*`, `if_ret_*`). A known condition
   leaves only the chosen branch (`if_dead_move`, `if_init_const*`,
   `if_ret_const*`).
3. **Deaths** follow the same paths. A value whose last use is in one branch
   dies there, and at the start of each other one (`if_destroy*`,
   `death_if_*`). One difference: `comptime if`/`elif`/`else` is a single
   branching with several arms, while a run-time `elif` is an `if` inside
   the `else`. So all the values that die at the start of the chosen arm die
   there together, the last declared first. With a run-time `elif`, those
   that die on leaving the first `if` come before those that die on leaving
   the second (`death_elif_ret_*`, `death_elif_both_*`,
   `death_three_else_*`; the programs `_ct` and `_rt` of a pair differ in
   nothing else, and pairs without `elif` agree). What follows the statement
   counts even when the chosen branch returns: a value that only the rest
   uses dies at the start of that branch (`death_return_rest*`).
   Paths are followed for each field. An initializer may set a field in
   each branch (`part_init*`), and `p.a`, moved out before, may get a new
   value in each (`part_local_moved`). What a branch replaces dies at the
   start of that branch, since the other branches keep it (`again_ct_*`,
   `again_or_*`, `again_init_again_no_else`). When every branch replaces it,
   or the condition is known, it dies after its last use, as before any
   assignment (`again_*_else_sets`, `again_true_*`, `again_cttrue_*`,
   `again_init_both_again`). A branch that gives `p.a` a value keeps all of `p`
   alive until there (`part_own_assigned`, `part_plain_assigned`).
4. **`comptime for x in e:`** runs the body once for each element of a
   constant `e`: a range, a list, a string or a value of a struct with
   `__iter__` (`for_range`, `for_list*`, `error_ctfor_*` in
   [comptime-params](../comptime-params/README.md)). In the body
   `x` is a constant (`for_as_param`, `for_assign`). `break`, `continue`,
   `return` and `else` work, also under a run-time `if` (`for_break`,
   `for_ct_break`, `for_return`, `for_else`). For paths it is a loop that
   may run zero times or many (`for_move*`, `for_init`). There is no
   `comptime while` (`while`).
   - `range` takes `start`, `end` and `step` by name too; another name is
     `noMatchingInit`, and a step of 0 gives no rounds (`range_*`, `rk_*`).
   - The block after `else` runs when no `break` ended the loop, also after no
     rounds. `x` is not known there. A `return` in it does not end the
     function, which is `missingReturn` without another (`el_*`).
5. **`comptime assert c, "m"`** stands in a function (`assert_file`,
   `assert_struct`). When it is reached and `c` is false, the program is
   rejected with `m`, a constant string (`assert_param_*`,
   `assert_fail*`). A condition known to be false ends the path, so no
   `return` is needed after it (`assert_false_*`, `assert_param_noret`).
6. **A condition is known** when its *normal form*
   ([comptime-params](../comptime-params/README.md), point 7) is `True` or
   `False` without running any code. This holds for a run-time `if` too
   (`known_*` is `comptime if`, `known_rt_*` the same with `if`).
   - Known: `True` and `False`; what is written with literals of numbers
     only; comparisons of integer constants, such as `K > 2`, and `n == n`
     for a parameter `n`; `==`, `!=`, `not` and `&` on `Bool` constants;
     `conforms_to`; `N == Int` where `N` is a constant that holds a type.
   - `and`, `or` and a conditional expression are known in `comptime if`
     when the left side is known and either decides or leaves a known right
     side. In a run-time `if` they never are (`known_and`, `known_rt_and`,
     `known_tern`, `known_rt_tern`). A chain such as `2 < K < 9` is known in both,
     when each comparison in it is (`known_rt_chain`, `kc_*`). `b or True` is not
     known. A conditional
     expression with two equal known branches is known (`known_tern_same`).
   - Not known, although constant: a call of a function, `min` and `len`
     included; `//`, `%` and `**` on a constant declared `Int`; a constant
     declared `Float64`; `==` of strings; a field of a constant; a
     conversion such as `Bool(N)`; and `n < n + 1` and `b == b` for
     parameters.
7. **Within a line** may stand any statement that starts with `comptime`, one with
   a block too, though no other with a block may: `if c: comptime if d: f()`,
   `x = 1; comptime assert n > 0`. An `else` on the next line belongs to the statement
   that starts the line. The `il_*` probes are in
   [comptime](../comptime/README.md).

## Probes

- `if_`, `for_`, `assert_`, `while`: the statements.
- `known_NAME` leaves a variable uninitialized when the condition is false,
  and reads it after, so it is accepted only when the condition is known to
  be true. `known_rt_NAME` is the same with a run-time `if`, and
  `known_sym_NAME` has conditions on parameters.
- `part_`: branches that read, set or move single fields. `again_`: values
  that a branch replaces.
- `death_`: deaths in branches. `random_N`: random programs with constants,
  parameters of functions and structs, and the three statements. The scripts
  that write them, and the same programs in run-time code, are in the
  project files under `comptime/`.

## Errors with no class

Two kinds of message have no class, since each is about a form that the
language does not have. The others have theirs in
[the classes](../../../docs/decisions/conformance-classes-comptime.md).

| Message | Probes |
|---|---|
| '…' must be inside a function; move this into a function body | `assert_file`, `assert_struct` |
| '…' cannot be used with '…' | `while` |

They are errors of syntax, so the programs are in `tests/parse/comptime.cases.json`,
with the line of the error.

## Status

As in [comptime](../comptime/README.md#status). This folder holds 554 probes.
In `again_init_raise_again` one branch raises and the other replaces a field;
the model destroys the old value too late, with a run-time `if` too (#1592).
