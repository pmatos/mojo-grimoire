# Feature: `else` on loops, and places as loop targets

Part of the small forms, a feature of the rule loop (#1819)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
beside [chains](../chains/README.md) and
[small-forms](../small-forms/README.md). It builds on
[destruction](../destruction/README.md), whose rules 1 to 3 say when values
die where paths split.

## Rule

This rule explains the recorded result of every probe in this folder. A
program written from it predicts the printed lines of 1,000 of 1,000 random
functions of nested loops with `else`, `break`, `continue` and `return`, of
which 25 are recorded (`r_*`).

1. **Meaning.** The `else` block of a `while` or `for` runs once, when the
   condition is false or the iterator is exhausted, so also after no
   iteration at all (`w_else`, `w_else_never`, `f_else_empty`). `break`
   leaves the loop past it (`w_else_break`, `f_else_break`), as do `return`
   and an error (`f_else_return`, `f_else_try2`). `continue` in the last
   iteration does not (`w_else_cont`).
2. **Not in the loop.** The `else` block is outside its own loop: `break` and
   `continue` there belong to the loop around it (`f_else_break_outer`,
   `f_else_cont_outer`, `x_else_break_if`), and are `notInLoop` when there is
   none (`f_else_break_top`, `x_else_continue_top`).
3. **Scope.** It is a block of its own. It sees neither the loop's variable nor
   what the body declares (`unknownVariable`, `f_else_i`, `f_else_bodyvar`),
   only names from outside (`f_else_i_outer`, `x_else_shadow`), and what it
   declares ends with it (`f_else_var`).
4. **Paths.** The end of the loop splits in two: through `else`, or past it by
   `break`.
   - A value that only one side uses dies where the other starts
     (`x_else_only_break`, `x_break_uses_not`). One that the body uses last
     dies before the `else` block, or at the `break` (`x_body_only_break`,
     `x_body_only_nobreak`).
   - A variable is initialized after the loop when both sides initialize it
     (`f_else_init`, `f_else_init_break2`; `uninitializedUse` in
     `f_else_init_break`). A move in either counts the same way
     (`f_else_owner_move_later`, `x_break_moves_after`).
   - A function whose loop has no `break` and whose `else` returns, returns on
     every path (`f_else_return`, `f_else_raise`); with a `break` it is
     `missingReturn` (`f_else_return_break`).
   - The iterator dies before the `else` block, and a list looped over without
     `^` at its own last use (`x_iter_temp`, `x_list_use`).
5. **`while True`.** The `else` block never runs, and no path enters it: what
   it reads need not be initialized, and it need not return (`w_true_else`,
   `x_deadelse`, `x_else_true_nobreak_missing`). Its types are still checked
   (`x_else_const_true_type`).
   Nor is there a path past it, so a value that the body always replaces
   before its `break` dies before the loop (`y_forever`, `y_forever_paths`).
6. The body is checked before the `else` block (`f_else_type_error_order`). A
   loop has at most one `else`, after which nothing else belongs to it, and no
   `elif` (`f_else_else`, `f_elif`: "unexpected token in expression", which
   has no class).

## Places as targets

- `for x in …` always declares a new `x` for the loop, even when a variable of
  that name exists, which keeps its value (`f_else_i_outer`, `t_ref_exist`,
  `t_uninit`). It cannot be changed (`immutablePlace`, `t_plain_mut`) unless
  it is written `var x` or `ref x` (`t_var`, `t_ref_decl`,
  `t_ref_range_mut`). `(x)` is the same as `x`, and `_` takes any value.
- Any other target must be a place that may change: a field, an element, or a
  call that returns a mutable reference (`t_elem`, `t_field`, `t_call_ref`).
  A target that is none is `immutablePlace`: a literal, a sum, a call that
  returns a value, a conditional (`tf_lit*`, `tf_val_*`, `tf_tern`).
- **How often the place is found.** Each iteration finds the place, with the
  calls in it and the check of its index, and then assigns the next value to it.
  When the place is found depends on the iterator:
  - One that gives values is asked after it: a range, a list, array or
    comprehension that the loop owns, `enumerate`, `zip`, or a struct with a
    `__next__` (`ti_list_lit`, `ti_list_call`, `ti_list_move`, `ti_comp`,
    `ti_enum`, `ti_zip`, `ti_own`). So the place is found once more than there are
    values, before the loop finds that nothing is left, and before the `else`
    (`t_call_ref`, `tf_call_else`). An index that is out of bounds only then still
    ends the program, also when there is no value at all (`tf_oob_end`,
    `tf_oob_empty`).
  - One that gives references is asked first: a list or an array in a place, the
    keys and values of a dictionary, a `Set`, a view, `reversed` of a list
    (`ti_list`, `ti_dict_keys`, `ti_set`, `ti_span`, `ti_rev_list`). The place is
    then found once for each element.

  A field of a subscript that a setter stores back, as in `for q[f()].n in xs`, is no
  place to find: only the calls in its index run at that time, and getter,
  assignment and setter all run when the value is assigned (`ts_range`,
  `ts_nested`, `ts_elem`, `ts_own`). So at the end of a range the index is
  computed once more, but the getter is not called (`ts_empty`, `ts_const_empty`),
  and a variable in the index is read when the value is assigned (`ts_var`).

  Several targets, as in `for xs[f()], k in pairs`, are all found at that time, in the
  order of the text (`ti_tups*`, `tp_*`). So `for xs[i], k in [(1, 2)]` also looks at
  `xs[i]` after the last round (`tp_oob_end`).

  `break` skips the last time (`tf_oob_break`, `tf_call_break_else`), and `continue` does not
  (`tf_call_continue`). A field of a variable needs nothing found.
- The value stays after the loop (`t_break_elem`), and an empty loop assigns
  nothing (`t_empty`).
- The value is copied or moved as an assignment does (`t_elem_T`), but it is
  not converted: an `Int` for a `Float64` element is `typeMismatch`
  (`t_conv`).
- A subscript with a setter is not such a place (`immutablePlace`,
  `t_getter`, `ts_whole`), nor is a value (`t_lit`, `t_call`) or a borrowed one
  (`t_readonly`).

## Where the compiler is likely wrong

`break` and `continue` inside an `else` block, that leave the loop around it,
are missing from the paths along which the compiler decides when values die
and which are initialized, also when they are under an `if` there. The
program jumps to the right place, but a value used after the outer loop can
be destroyed before that use and once more after it, or never, a variable
that is never set can be read, and one that is set can be rejected as
`uninitializedUse`:

```mojo
for i in range(2):
    for j in range(1):
        pass
    else:
        break
use(t)            # t was destroyed before the loop
```

Rules 2 and 4 say what the fixed compiler does. All 4 of 800 random programs
that missed the prediction had such a jump, and none of the 1,000 without one
did. No probe records such a program where it matters. It has a draft report
(#177).

A field as the target of a loop, whose struct is not used after it, dies twice
in each iteration (D-0018), so no probe records that either.

A target whose call can raise is rejected as `uninitializedUse` of an
"(expression temporary)", also in a `try` or a function that `raises`
(`tf_raise`, `tf_raise_2`), though the same call as the target of an assignment
is accepted. It has a draft report (#177).

## Probes

`T` prints when it is made, copied and destroyed. `w_*` and `f_*` are `while`
and `for` with an `else`, `x_*` where values die and what is initialized
around it, and `t_*` the targets. `tf_*` are more forms
of targets, over a range or a list, `ti_*` the kinds of iterators, `ts_*`
subscripts with a setter, and `tp_*` several targets. In these `e`
prints its argument and returns it, so it shows when the target is evaluated.

## Status

The model follows the rules above (#1819). It also agreed with a prediction
on 2,000 random programs of loops with an `else`. `behind.json` lists the 21
probes on which it is behind:

- a call in parentheses or among several targets, and targets that start with an
  operator, which it does not read (`tf_*_paren`, `tp_call_value`, `tf_lit_neg`,
  `tf_tern`, `tf_val_add`, `tf_val_elem`);
- several places that take the values of a new tuple, which it copies instead of
  moving them (`tp_T`), a tuple of another length, for which it gives another error
  (`tp_wrong_len`), and a place that `enumerate` reads (`tp_enum_place`, #1822);
- a field of a value, which it assigns to (`tf_val_call_field`);
- a target whose call can raise (`tf_raise*`, see above);
- a source of which it does not know the type (`tf_ty_src_first`), and iterators
  that the program declares (`ti_own*`, `ts_own`, #2047);
- moves into an array literal, which are missing without a target too
  (`tf_call_T_lit`, `tf_ref_fn_T_copyvar`), and a copy of a place into itself
  (`tf_call_T_same`).

Three syntax errors (`f_elif`, `f_else_else`, `t_type_ann`) are in
`tests/parse/small_forms.cases.json`, with the line that the compiler reports.
