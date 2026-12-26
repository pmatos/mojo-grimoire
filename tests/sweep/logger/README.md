# Feature: logging

A part of the feature *logging, random numbers, paths and temporary files*
(#2048) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). The
other parts are [random](../random/README.md), [paths](../paths/README.md)
and [file-system](../file-system/README.md).

Settled features the probes combine it with: `print`, compile-time values
([comptime](../comptime/README.md)), copies, moves and deaths, `Writable`.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **A `Level`** (`std.logger`) is a struct that holds one `Int`, `_value`
   (`lh_level_value`, `lh_level_field_mut`).
   - The seven names are constants: `notset` 0, `trace` 10, `debug` 20,
     `info` 30, `warning` 40, `error` 50 and `critical` 60. Each has an
     upper-case twin, as `Level.INFO` (`lh_level_upper`, `li_upper`).
   - `Level(n)` makes one from an `Int`, by position or as `_value=`
     (`lg_level_make`, `li_level_kwfield`). There is no conversion from a
     number, a text or nothing (`lh_level_implicit`, `lh_level_noarg`,
     `lh_level_str`), and none to `Int` (`lh_level_int`).
   - The six comparisons compare the numbers, at compile time too
     (`lg_level_cmp`, `li_level_comptime`), and `max` and `sort` follow
     (`li_level_max`, `li_level_sort`). A number is not a `Level` in one
     (`lh_level_compare_err`). A `Level` is copied implicitly
     (`li_level_copy`) and has no hash (`lh_level_hash`).
   - `v.color()` is the color of its head on a terminal: green for `trace` and
     `debug`, yellow for `info`, blue for `warning`, magenta for `error`, red
     for `critical`, and `none` for any other. It prints as nothing elsewhere,
     and its `repr` is `Color.yellow` (`lg_color`, `ll_color`).
   - It is written as its lower-case name, or as nothing when the number is
     none of the seven (`lg_level_print`, `lg_level_make`). Its `repr` is
     `Level(_value=Int(30))` (`lg_level_print`).
2. **A `Logger[level]`** has its level as a parameter, so two loggers with
   different levels have different types (`lg_level_mismatch`,
   `li_assign_other`), and a level that is known only at run time is
   `valueAsType` (`lg_level_dyn`).
   - `Logger[v](fd=stdout, *, prefix="", source_location=False)` makes one.
     `fd` is `stdout` or `stderr` (`lg_stderr`, `lh_init_kwonly`), not a
     number or a file (`lh_init_fd_int`, `lh_fd_file`). `prefix` has a name
     only (`lg_posprefix`) and is copied into the logger (`lh_prefix_var`).
   - Without a level, as in `Logger()` or `Logger[]()`, it is `default_level`,
     which is `notset` in an ordinary build (`lg_default_level`,
     `li_noarg_level`, `lg_plain`, `lj_env`).
   - A logger is copied implicitly, moves, is a constant, a field, an
     element or a default value like any struct (`lg_copy`, `li_move`,
     `lg_comptime`, `lh_struct_field`, `li_list_of_loggers`,
     `li_default_param`). A function takes one of any level with `Logger`,
     `Logger[_]` or a parameter (`lg_param_def`, `li_unbound`, `li_generic`).
     It cannot be printed or compared (`lh_print_logger`, `lh_eq_logger`),
     and `l.level` cannot be assigned (`li_assign_level`).
3. **`trace`, `debug`, `info`, `warning` and `error`** write one message, if
   the logger's level is not 0 and not above the level of the method. So a
   logger with `notset` writes nothing, though its number is the lowest,
   while one with `Level(-5)` writes everything (`lg_level_all`, `lh_neg`,
   `lg_level_make_logger`).
   - The call `l.info(a, b, sep=" ", end="\n")` is the call
     `print(head, a, b, sep=…, end=…, file=fd)` in which `head` is written
     with no separator after it. `head` is the prefix, or `info::: ` with the
     name of the method when the prefix is empty (`lh_prefix`,
     `lh_prefix_empty`, `lh_sep_end`, `lh_order_print`).
   - So the arguments are what `print` takes: any number of `Writable` values,
     t-strings and packs included (`li_tstring`, `li_pack`, `lh_error_obj`,
     `ll_pack`, `ll_generic`). What a `write_to` prints itself comes out before
     the message (`lh_write_logs`, `ll_many`). `sep` and `end` must be literals: a `String` or a view
     of one is `typeMismatch`, as is a number (`lh_sep_kinds`, `lh_sep_span`,
     `lh_sep_int`). Another keyword is `unexpectedKeyword` (`lg_kw_err`).
   - The arguments are evaluated and destroyed in the same way whether or
     not the message is written: left to right, then the temporaries die, the
     last one first, after the text is out (`lg_args_run_disabled`,
     `lg_owned_disabled`, `lh_arg_raises`, `lh_deaths`, `lh_print_same`). Only
     the `write_to` calls are left out. Errors in them are found all the same
     (`lh_arg_err`).
   - They do not raise (`lh_not_raise`) and give `None` (`lh_result`).
     Another name is `unknownAttribute` (`lg_wronglevel`), and a method
     without its call is `unsupportedBoundMethod` (`lh_method_ref`).
4. **`critical`** writes its message under the same condition and then
   always ends the program, also when nothing was written. The checker does not
   know this: a function that ends in it still needs a `return`
   (`lh_crit_unreachable`).
5. The names must be imported (`lg_noimp`), from `std.logger` or
   `std.logger.logger`, or used through the module (`lh_module`,
   `lh_module_as`, `lj_module_level_names`). A struct `Logger` of the program
   is its own (`li_name_own`).
   A method named without a call is no value, as for any struct (`lr_*`, `lh_method_ref`).

## Not recorded

| What | Result |
| --- | --- |
| `critical` in any form | the message, if enabled, then the program ends with an illegal instruction and a dump of its stack, which changes from run to run (#172); `try` does not catch it |
| `Logger[v](source_location=True)` | `[FILE:LINE:COLUMN] ` stands between the head and the first value, with the place of the call's opening parenthesis and the full path of the file; `location=` replaces the place (`lk_given`), and does nothing without `source_location` (`lh_loc_given`) |
| a build with `-D LOGGING_LEVEL=info` | sets `default_level`, upper or lower case alike; any other text gives `notset`. A variable of the environment with this name does nothing, at build or run time (`lj_env`) |
| output to a terminal | the head is colored |
| an argument that is not `Writable` | rejected with a message that has no class |
| `from logger import …`, `from std.logger import default_level` | rejected with a message that has no class; the second name is in `std.logger.logger` |
