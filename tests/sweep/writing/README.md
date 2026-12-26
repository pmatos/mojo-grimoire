# Feature: how often a value is written, and defaults beside own methods

A feature of the rule loop (#2056)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
`print`, `String`, `repr`, `format`, `join`, `Error` and the asserts do with a
struct that declares `Writable`, and what a trait's default method does beside
an own method of its name that does not fit. What a writer is, and the pieces
it is given, is in [writers](../writers/README.md). `write_to` in the probes
prints when it runs, so that the times it runs can be counted.

In one sentence: a `String` that takes several values writes them all once only
to count the bytes, and then again to keep the text, where 23 bytes decide
whether writes within these are doubled in turn.

## Rule

### How often

1. **`print` writes each argument once** (`st_print`, `st_print_long`,
   `fm_print_owner_*`), and so does `repr`, and `format` for each `{}` or
   `{!r}` that names it (`fm_repr_owner`, `fm_format_owner*`,
   `ps_format_rep`). A t-string writes each part once where it is
   itself written, in `String(t"…")` too (`ps_t_string`).
2. **`String(a, b, …)` and `Error(a, b, …)` write all their arguments twice**:
   all of them to count, then all again, even a single one (`st_one`,
   `st_two`, `fm_string_owner`, `st_err1`, `ps_err`, `ps_raise_err`).
3. **`s.write(a, b, …)` of a String** writes one argument once, and two or more
   twice as in point 2 (`st_write1`, `st_write`, `h_write1`, `h_write2`).
4. **`w.write(a, …)` where `w` is a writer of any type** and stands for a
   String writes its arguments twice, one alone included
   (`ps_write_nested_one`, `ps_three_deep`, `ps_generic_w`). `a.write_to(w)`
   writes once (`xb_own_nested`), and so does each call when `w` stands for
   the line of `print`, for the counter of points 2 to 4, or for a writer of
   the program (`ps_buf`, `ps_print_file`).
5. **23 bytes decide what the second time writes to.** When the String has at
   most 23 bytes with what was counted, the values are written to the String
   itself, so that `w.write(…)` within them is doubled again by point 4. With
   more, they go through a buffer, for which `w` is no String, and nothing
   within is doubled (`h_*`, `k_nested`, `l_nested*`). What the String holds
   before counts (`h_grow`, `l_append_then`), its capacity does not
   (`l_write2_res`). What is written once and not counted (`repr`, `format`,
   `s.write(a)`, `a.write_to(s)`) always goes to the String itself.
6. **So writes within writes multiply**: with `w.write(self.inner)` in
   `write_to`, `String(x)` of a short text writes `inner` once while counting
   and twice afterwards (`ps_three_deep`, `xb_str_nested*`). A tuple, a `Dict`,
   an `Optional` and the default for structs hand on the writer that they got
   (`ps_opt`, `ps_tup`, `ps_dict`, `ps_default_nested`, `m_tup`, `m_dict`). A
   list, an array and a `Set` write their elements through a writer that is no
   String, so nothing within them is doubled (`ps_list`, `m_list`, `m_arr`,
   `m_set`, `m_arrarr`). Their `repr` does the same.
7. **`sep.join(xs)`** first writes every element to count. When the text has at
   most 23 bytes, it then writes the first with `s.write(x)` and each other one
   with `s.write(sep, x)`, twice by point 3; a longer text has each once more
   (`jn_*`, `ps_join4`, `ps_join_empty_sep`, `k_threshold`, `k_one`,
   `l_join*`).
8. **An `assert_equal` that fails** writes `String(lhs)`, then `String(rhs)`
   (`xb_assert_fail*`, `ps_assert`).
9. **The arguments are made in order, written, and die after the call** in the
   reverse order (`st_two`, `fm_print_owner_*`, `st_getter`).

10. **A `print` holds its line back, up to 4,096 bytes of it.** So what `write_to`
   prints comes out before the line (`ln_short`). A piece that does not fit beside
   what is held sends that to the output first, and a piece of more than 4,096
   bytes goes out at once (`ln_fit`, `ln_full`, `ln_long_piece`). `sep`, `end`
   and the signs of a list are pieces like any other (`ln_sep`, `ln_end`,
   `ln_list`), and bytes count, not characters (`ln_bytes`). `o.write(…)` with
   `var o = stdout` holds nothing back: each piece goes out as it is written
   (`ln_direct`, `input/se_order_inside`).

### What cannot be written

11. A value with no `Writable` is `notPrintable` in `print` and `format`,
   `noMatchingInit` in `String(…)` and `repr(…)`, `noMatchingMethod` in
   `s.write(…)` of a String, and `typeMismatch` in `join` (`fm_*_notw`,
   `xb_write_none`). A generic function
   needs the bound (`gn_nobound`).
12. A struct that declares `Writable` and has a field that cannot be written is
    an error only where it is written (`df_bad_field_*`), after every other
    check; a list of elements that cannot be copied likewise
    (`df_noncopy_list`). The program must run the function that writes it
    (`fd_1`, `fd_18` to `fd_20`). With an own `write_to` only its representation
    is missing, with an own `write_repr_to` only the other text (`fw_9` to
    `fw_11`, `fw_14`). `format` asks for both of each argument, whatever its template
    says (`fw_1` to `fw_6`, `fw_13`, `fw_15` to `fw_17`), and `join` for the
    first alone (`fw_7`, `fw_8`).

### A default beside an own method of its name

This holds for every trait with a default method, `Writable` with `write_to`
and `write_repr_to` among them.

13. **An own method that fits the trait's stands for the default.** `read self`
    fits `mut self`, and the names of the parameters by position are free
    (`rq_name`, `rq_kw_default_name`, `td_kwname`).
14. **Otherwise the default is there as well, as another overload**:
    - with other parameter types, or another number of them, a call takes the
      one whose arguments fit (`td_type`, `td_extra`, `rq_extra`, `rd_extra`,
      `rq_two*`, `rd_string`);
    - when the two differ only in `raises`, a call takes the default
      (`td_raises`, `rq_raises*`);
    - when they differ in the result, in `mut self`, or in an extra parameter
      with a default value, a direct call is `ambiguousCall` (`td_result_call`,
      `td_mutself`, `rd_result*`, `rd_mutself`, `rd_extra_def`, `bd_3`,
      `bd_6`), unless the receiver is a value that no variable holds, which no
      `mut self` takes (`bd_2`). The struct
      may be used all the same where the trait is asked for, which takes the default
      (`td_mutself_nocall`, `rq_result`, `rq_mutself`);
    - with `var self` a call on such a value runs the own one (`bd_14`, and
      [members-places](../members-places/README.md));
    - a static method, or one whose type parameters ask for more, stands
      beside the default as well (`td_static`, `rq_static`,
      `td_generic_method*`), and a call that both fit runs the static one,
      which has fewer parameters (`bd_22`).
    A field with the name of the default is `duplicate` (`bd_23` to `bd_26`; in
    [hashers](../hashers/README.md), `bd_19`).
    The traits of the program are no exception (`tq_*`, `tr_*`), and a call through one
    of two traits runs the default of that one (`ts_other_via`). A default of a trait of
    the program that inherits `Writable`, `Hashable`, `Equatable` or `Comparable` for a
    method that the library's trait gives too is a second default, so it is
    `traitConformance` in each struct without an own method (`writers/eo_trait_inherits`,
    `hashers/hc_trait_default`). That error comes after all others (`tr_main`, `tr_eqm`).
15. **What asks for the trait always takes the default then**: `print`,
    `String`, a generic function, another default (`rd_both`, `rq_raises`,
    `rd_inner`). `write_to(self, mut w: String)` is therefore not what `print`
    runs, but a direct call with a `String` runs it (`rq_string`,
    `rd_string`).
16. `write_repr_to` with no own version writes the default form with each
    field's `repr`, whatever `write_to` does (`xe_repr_to_only`,
    `df_only_repr*`, `rq_two_repr`). The two defaults do not call each other;
    own ones may (`xe_repr_to_calls_to`, `xe_mutual`). An own one that does
    not fit stands beside it as in 14 (`bd_1` to `bd_11`).

### `^` after a value

Values in parentheses came up with the receivers of `write_to`.

17. **`(a)^` is `a^`**, with any number of parentheses (`vt_1`, `vt_3`, `vt_4`,
    `vt_8`, `vt_9`, `vt_11`).
18. **`^` after a value that no variable holds does nothing**: after a call, an
    operator, a tuple, a slice, and before a member (`vt_2`, `vt_5`, `vt_17`, `vt_27`,
    `vt_31`, `vt_39`, `vt_50`, `vt_53` to `vt_55`). A field can be taken out of such a value
    (`vt_33`), and a second `^` does nothing either (`vt_34`).
19. **After a constant it is an error**, `transferFromConstant`: a literal of a
    number, a text or a truth value, `None`, and what operators make of literals
    (`vt_6`, `vt_13` to `vt_16`, `vt_29`, `vt_44`, `vt_52`). With a variable
    among the operands it is no constant (`vt_7`, `vt_12`).
20. After a literal of a list or a dictionary, a subscript, and a call that
    returns a reference it is `transferFromElement` (`vt_18`, `vt_26`, `vt_32`,
    `vt_41`, `vt_47`).
