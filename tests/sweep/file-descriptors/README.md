# Feature: file descriptors

A feature of the rule loop (#2509)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
program reads and writes by the number of an open file. It has four folders.
This one covers the number, the raw descriptor, the standard streams and the
order of the output. [descriptor-owners](../descriptor-owners/README.md) covers
the owned and the borrowed descriptor, [pipes](../pipes/README.md) a pipe within
one program, and [file-constants](../file-constants/README.md) the names of flags
and of kinds of files. The feature adds to [input](../input/README.md), which has
the file handles and `stdout`, and to [system-calls](../system-calls/README.md),
which has the same calls without the library.

In one sentence: a raw descriptor is only a number, an owned one must be ended
by the program, a borrowed one keeps its owner alive, and each write goes to the
system at once.

## Rule

This rule explains the recorded result of every probe in this folder. A name in
another folder stands with that folder.

**The names.** `RawFileDescriptor` and `BorrowedFileDescriptor` need no import.
`FileDescriptor` comes from `std.io` (`descriptor-owners/ow_no_import`).
`std.io.file_descriptor` has the three types, and `std.io.file` the raw and the
owned one (`co_names_*`), also by `*` (`xs_names_star`). No other module does
(`co_names_wrong_module`, `co_names_sys`). A program may declare the names itself
(`co_names_own_*`, `xs_own_module_descriptor`), and a module may pass them on
(`mo_reexport`).

**The open file and its number.** An open file has the lowest number that is
free. 0, 1 and 2 are standard input, output and error, so the first file has 3
(`cl_open_order`, `cl_handle_number_after_death`). The open file, not the number,
has the position and the append flag. A copy of a number shares both, and a
second `open` has its own (`xr_flush_other_number`, `or_two_files`).

1. **`RawFileDescriptor(value: Int32 = 1)`**, a name of the prelude, holds a
   number and owns nothing (`rw_default`, `rw_kw`).
   - A literal converts to the `Int32`; an `Int`, a `UInt8` or a `Bool` does
     not: `noMatchingInit` (`rw_int`, `rw_uint8`, `mr_from_bool`). `1.0` is a
     `violatedConstraint` (`mr_from_float`). `RawFileDescriptor(f)` takes the
     number of a `FileHandle` (`rw_from_handle`), and no value of the three
     descriptor types (`rw_from_owned`, `rw_from_borrowed`, `xr_from_raw`,
     `xr_from_stdout`). Nothing converts to it without the call, no literal either
     (`rw_handle_convert`, `xr_assign_literal`, `xr_param_literal`).
   - It does not keep the file open. The handle dies after its last use, and
     what is written to the number then is lost, or goes to the file that has
     the number next (`rw_handle_dead`, `rw_from_temp_handle`, `mr_raw_of_temp`,
     `cl_number_reused`, `xr_with_number_after`). An assignment to the handle's
     variable closes the old file before the new one opens, since the old handle has
     no later use, so the new file gets its number (`xr_handle_reassigned`,
     `xr_reopen_fails`). A field, an element and a `mut` parameter hold the old one
     until the new one is there (`xr_field_reassigned`, `xr_element_reassigned`,
     `xr_mut_param_reassigned`). A handle that moves or is swapped
     keeps its number (`xr_handle_moved`, `xr_handle_swap`).
   - Its field `_value`, which `_raw()` gives too, is the `Int32`
     (`rw_value_type`, `rw_value_set`). `RawFileDescriptor(unsafe_unchecked_value=n)`
     takes a negative number as well (`rw_unchecked`), and -1 in an `Optional` is
     `None` (`rw_optional_unchecked`, point 10).
   - It copies as a number does, and may be a constant, a parameter, a field, an
     element or a default value (`rw_copy`, `rw_move_then_use`, `rw_comptime`,
     `rw_parameter`, `rw_list`, `rw_dict`, `mr_default_argument`). As a parameter
     it is compared by its number (`xr_param_default`, `xr_param_types_differ`).
   - It is a `Writer`, has no text, no hash and no operator, and is no condition
     and no `Int` (`rw_traits`, `rw_string`, `rw_repr`, `rw_bool`, `rw_dict_key`,
     `xr_equal`, `xr_less`, `xr_hash`, `xr_int`). So a struct with such a field
     cannot derive `Equatable` (`traitConformance`) or `Writable`
     (`violatedConstraint`: `xr_struct_equatable`, `xr_struct_writable`).
   - A handle gives it as `f._get_raw_fd()` too, and has the owned one in its field
     `_fd` (`fh_get_raw`, `fh_fd_field`). `f.write_once(bytes)` is one write, which
     gives how many bytes it wrote or raises an `IOError` (`fh_write_once`).
2. **Writing** by a raw or a borrowed descriptor: `write_string(string)`,
   `write_bytes(bytes)` and `write(values…)`.
   - The descriptor must be a place that can change, though nothing in it does:
     `immutablePlace` for a parameter that is only read, a new value or the
     variable of a loop (`rw_write_immutable`, `rw_write_rvalue`,
     `rw_list_iter`). So `r.write(r._value)` is an `argumentExclusivity`, and
     `r.write(r._raw())` is not (`rw_optional`,
     `descriptor-owners/xb_write_own_number`, `descriptor-owners/xb_write_own_raw`).
   - `write_bytes` takes what converts to a `Span` of `UInt8`, a list or an array
     too, and no text and no other numbers (`rw_write_bytes`, `rw_write_bytes_text`,
     `xr_write_bytes_*`). `write_string` takes no t-string, and `write` does
     (`xr_tstring*`). The bytes go out as they are (`rw_write_utf8_part`,
     `mr_utf8_parts`).
   - It writes at the position of the open file and moves it on
     (`rw_from_handle`, `rd_rw_shared`). If the position is past the end, the gap
     fills with zero bytes, also when another `open` has emptied the file
     (`xr_seek_past_then_write`, `xr_truncated_under`). With the append flag, which
     mode `"a"` sets, a write first moves the position to the end (`rw_append`,
     `xr_append_position`). Writing no bytes moves nothing and fills no gap
     (`xr_append_empty_write`, `xr_gap_empty_write`).
   - **A write that fails is silent** and moves nothing: to a number that is not
     open, to a file open for reading only, to a directory, to standard input
     (`rw_not_open`, `rw_read_only_write`, `xr_failed_write_keeps_position`,
     `descriptor-owners/xb_directory`, `cl_write_stdin`, `mr_borrowed_raw_number`).
     So is a `print` or a `write` of a `FileHandle`, whose `write_all` and
     `write_once` raise and whose `write_string` and `write_bytes` abort
     (`xr_handle_closed_methods`, `la_print_closed_handle`).
3. **Reading.** Only a raw descriptor has `read_bytes(buffer)`. It fills a
   `MutSpan` of `UInt8` from its start, with one read of the system, and gives
   the number of bytes, 0 at the end (`rd_file_kept`, `rd_slice`, `rd_stdin`). The
   rest of the buffer stays as it is, all of it after an error
   (`xr_error_position`). After the end it goes on if the file has grown
   (`xr_read_after_end_grows`).
   - The buffer is a list, an array or a part of one that can change, not a new
     one: `typeMismatch` (`rd_int_buffer`, `rd_const_buffer`, `rd_new_buffer`).
     The descriptor must be able to change (`rd_immutable_self`).
   - An error is an `IOError` with the text `read: REASON (os error N)`
     (`rd_not_open`, `rd_write_only`, `rd_directory`, `cl_read_stdout`).
   - `input()`, `open("/dev/stdin", "r")` and the number 0 read one after the
     other: `input()` takes its line and no more (`rd_stdin`, `la_input_lines_then_raw`,
     `la_handle_stdin_then_raw`, `xs_dup_stdin`).
4. **`isatty()`** of a raw or a borrowed one, and `isatty(n)` of `std.os`, is
   `False` for all that is no terminal, and for a number that is not open
   (`rw_isatty`, `xr_os_isatty`).
5. **`close()` and `fchdir()`** of a raw descriptor need nothing that can change
   (`cl_immutable`). `close` ends the number for every value that holds it: a
   second `close`, one of the handle too, is
   `close: Bad file descriptor (os error 9)`, and a handle that dies ignores that
   (`cl_twice`, `cl_raw_closes_handle`, `cl_handle_dies_closed`). If another file
   has the number by then, that file is read, written and closed
   (`cl_dead_handle_closes_other`, `xr_handle_reads_other`).
   - `fchdir()` makes an open directory the working directory (`fc_basic`,
     `fc_there_and_back`), and the number may be closed after it
     (`xr_fchdir_closed_dir`). Its error for a file is number 20 (`fc_file`). It
     also works for a directory that was removed, in which no file can be opened
     (`xr_fchdir_removed`).
   - A file that is removed, or replaced by a new one of its name, lives on for the
     numbers it has (`cl_removed_file`, `xr_removed_and_made_again`).
6. **`print(…, flush=True, file=x)`** flushes nothing, as nothing is held back,
   but it changes an open file that is open for writing and has no append flag: it
   sets the flag for good and moves the position to the end. This happens after
   its text is out (`xr_flush_text_in_middle`), also when there is no text
   (`xr_flush_nothing_printed`), once (`xr_flush_twice`), for every number of the
   open file (`xr_flush_copy_then_handle`), and for the number 1 when that is a file
   (`xs_flush_number_one_position`). A file open for reading only, one of mode `"a"`
   and a new `open` are as before (`xr_flush_read_only_position`,
   `xr_flush_append_file`, `xr_flush_reopened`). At compile time it is a
   `failedEvaluation`, but not with `flush=False` (`xr_comptime_flush*`). The human
   ruled this a compiler bug on 2026-12-30: `flush=True` leaves the position and the
   flag alone ([record](../../../docs/conformance/compiler-bugs/issue-2509-print-flush-append.json)).
   The model follows the compiler until the departure has its entry in the decision
   log. A PR of its own then changes the model.
7. **Order of the output.** Each write is a call of the system.
   - `print`, `write*` on 1, on a copy of 1 and on `stdout` come out in the order
     in which the program makes them, with a part of a line too (`or_print_raw`,
     `or_print_no_newline`, `or_owned`). What C's `puts` holds back comes later
     (`or_c_puts`, `xs_flush_order`), what its `write` writes does not
     (`or_c_write`). It goes to what has the number 1 by then, or is lost
     (`xs_puts_to_new_file`, `xs_puts_then_closed`). A copy of the standard error has it
     where that has the number, however the program ends (`en_puts_*`).
   - An error that leaves `main` is two lines on the number 2, a fixed one and
     `Unhandled exception caught during execution: TEXT`. They come before the functions of
     `atexit` and before what C holds, and go to the file, the pipe or the output that has
     the number, or are lost (`en_raise_*`). `exit` writes nothing (`en_exit_shown`).
   - `write(a, b)` writes each part as its value gives it, so that a `print`
     inside a `write_to` stands between them (`or_write_parts`,
     `xs_write_steps`). `print`, and `write` of a `FileHandle`, gather their text
     in 4,096 bytes. A part that does not fit sends what is held first, and a part
     longer than that goes out by itself (`or_print_parts`, `xs_print_buffer_steps`,
     `xs_print_exact_buffer`, `mr_long_then_inside`). So a `write_to` that closes
     the number loses what `print` holds, but not what `write` wrote before
     (`xs_print_closes_inside`, `xs_raw_write_closes_inside`).
   - The values that the call made die after the text, the last made first
     (`or_deaths`, `or_deaths_print`). `file=` and `flush=` are evaluated in their
     places among the arguments (`or_file_expression_order`, `fl_sep_between`).
     `flush` takes what converts to a `Bool`. Another type of either is a
     `typeMismatch`, and every other error of the call comes first (`fl_*`).
8. **The streams are the numbers 0, 1 and 2**, whatever has them now.
   - After `RawFileDescriptor(1).close()` what `print` prints is lost, and a file
     that is opened next gets the number and the text, the prompt of `input` too
     (`or_closed_stdout`, `or_closed_stdout_reopen`, `mr_print_follows_number_one`,
     `xs_prompt_follows`). The other two likewise (`xs_three_reopened`,
     `la_stderr_reopen_raw`), and with a pipe (`la_pipe_is_*`,
     `pipes/xp_two_numbers_free`).
   - `input()` reads a line from the position of the open file that has 0
     (`xs_input_from_file_then_raw`, `xs_input_rw`). When 0 is closed or not open
     for reading, it raises an `Error` with the text `stream is not open`, after its
     prompt (`or_closed_stdin`, `mr_input_after_close`, `mr_stdin_write_only`). For a
     directory it is `EOF` (`mr_stdin_directory`).
   - `/dev/stdin` is what has 0: a file is opened anew, with a position of its own,
     and there is none when 0 is closed (`xs_devstdin_file`,
     `xs_devstdin_after_close`). A handle opened before goes on
     (`xs_devstdin_outlives_zero`).
   - C's `dup2` puts the first stream back, which the library cannot
     (`xs_dup2_redirect`).
9. **Compile time.** A raw or an owned descriptor can be made of a number, and
    writing works, though its text is not part of the run (`ar_comptime_function`,
    `la_comptime_owned`, `ar_comptime_not_written`, `la_comptime_write_not_open`).
    All else is a `failedEvaluation`, also in a `try`: reading, closing, copying,
    `isatty`, `fchdir` and a pipe (`la_comptime_*`, `pipes/pi_comptime`). So is a
    negative number (`rw_comptime_negative`).
10. **Sizes.** Each of the three types takes 4 bytes, and so does an `Optional` of
    it, since -1 stands for the empty one (`rw_sizes`, `descriptor-owners/ow_sizes`,
    `descriptor-owners/bo_sizes`).
    - So such an `Optional` is `None` whenever the number is -1: when it is asked, not
      when it is made (`xr_value_minus_one`, `ni_*`). `value()` of it aborts, `take()`
      too, a list made of it is empty, and it equals `None`. C gets it as one `Int32`.
    - Its memory holds that number: an address of it reads -1, also byte by byte, and a write
      there fills it. `unsafe_value()` and `unsafe_take()` give the -1 (`nm_*`).
    - A tuple uses the element with the most unused patterns, the first of equals. A
      text, a list and a view have more than a number, and a pointer or a handle has as
      many. So `Optional((none, 1))` is `None` where `none` has the number -1, and
      `Optional((none, "a"))` is not (`ni_tuple_*`).
    - Only the types of the library do this. A struct of the program with a field `_fd`,
      `_value` or `_file` is laid out as any other (`lo_*`, `gn_fd_named_fields`).
11. **Order of errors.** Errors of names and types in any function come before
    a value that is used after its end, then comes a lost owner, and then what fails
    at compile time (`ar_two_errors_*`, `xe_*`).

## Combined with

Branches, loops and `try`, fields, elements, tuples and dictionaries (`rw_field`,
`rw_list`, `rw_tuple`, `xr_list_of_handles`, `xr_dict_of_handles`, and no loop
over a list of handles: `xr_list_of_handles_loop`), generic functions
and writers of the program's own (`rw_writer_param`, `mr_tee`), closures
(`ar_closure*`), destructors that write (`ar_struct_deinit*`), references that a
function returns (`la_borrow_*`, `xr_ref_return`), compile-time code (`ar_comptime_*`),
C functions (`ar_c_*`, `or_c_*`), `Logger` (`xr_logger_*`), tests
(`xr_assert_raises`) and modules (`mo_*`).

## How the hypothesis changed

The first one had the three types, who closes and that `print` takes only a borrowed
one. The probes added that a failed write is silent, a copy shares the position,
`write` sends each part by itself, a pipe closes after its last use, a write that
nobody can read ends the program, and `print` follows the number 1. A second agent
challenged this with 275 programs. They broke one sentence, that `flush` is as usual
(point 6), and added the gap of zero bytes, how the 4,096 bytes fill, what a view of
two files is, and what a view shows after its owner is assigned again.

## Not recorded

| What | Result |
| --- | --- |
| a negative number at run time, `RawFileDescriptor(-1)` or a literal past 2^31 - 1 | `ABORT:` with the place in the library, and an illegal instruction, as for any [abort](../file-system/README.md#not-recorded) |
| `write_string` or `write_bytes` of a `FileHandle` whose number is closed | the same, with `write() syscall failed` |
| a write that fails, built with `-D ASSERT=all` | an assertion fails and the program stops; it is silent by default |
| C's `fcntl` or `dup2` that asks for a number from 1024 on | a copy or an error, as the machine's limit of open files says; outside the subset |
| a failed check, such as an index, where a copy of 1 or a file has the number 2 | the report, with addresses of the machine, goes there; outside the subset |
| `isatty()` of a terminal, run by hand | `True`. The recorder gives the program three pipes and no terminal |

## Status

The model follows the rule (`lean/MojoGrimoire/Parse/DescriptorSource.lean`, `Core/OpenFiles.lean`,
`Interp/OutputText.lean`). Generated programs, 310 that combine descriptors with loops, `try`, functions,
destructors and C, found that a view of a number was taken without its origin, also for a struct of the program.
The checks after elaboration found that a variable could not name the origin of such a view (`gn_*`).

## Open: origins inside other brackets

The rule, from the probes `br_*`, for a struct `V` with an origin parameter as for `BorrowedFileDescriptor`:

- The name alone, `List[V]`, `Optional[V]` or `f[V]()`, is a `typeMismatch` wherever it is written, also for a value
  that holds nothing.
- `V[_]` is allowed only in the type of a parameter, at any depth: `def f(xs: List[V[_]])` takes any origin. In the type of
  a variable, a field or a result, and in the brackets of a call, it is a `typeMismatch`.
- `size_of` and `align_of` have no matching function for either.

The model does not follow this rule yet: 34 of the `br_*` probes are behind under #2509. It takes most of these types, or
gives another class of error. Three attempts at the rule failed. The first did not reach the types of a program without
compile-time code. The second also refused `V[_]` in the type of a parameter. The third left 13 probes: the parser gives
the name alone its open origins also inside brackets (`heldType?`), and a tuple takes its origin from the value before
the type is checked.
Whether the feature may land like this, and whether a fourth round may follow, is asked in #2569.

Each of these probes stands for a whole class of declarations, not for one program: any parameter, field, variable or
result whose type has such a view in brackets. One more is `def f(x: Optional[BorrowedFileDescriptor]) -> Int`, which the
compiler refuses and the model takes.

Six more probes are behind, each by a rule of another feature that also fails for a struct of the program (#2501):

- `xr_param_default`: a struct as a parameter in brackets is compared by its text, not by its value.
- `mo_helper`: a struct of another module that must be ended cannot end its own field in `finish(deinit self)`.
- `br_function_type`: the type of a function that takes a view, `def(V) -> None`, is refused as the type of a parameter.
- `nm_owned`, `nm_owned_read_only`: after `Pointer(to=o)`, an `Optional` that must be ended counts as lost
  (`explicit-destruction/ed_optional_pointer_*`).
- `br_open_generic_struct_argument`: a generic struct of the program, `Box[V[_]]`, does not take the origin from the argument.

`br_open_two_same_origin.mojo.held` prints `6` in Mojo. The model accepts it, but rejects its elaboration (`uninitializedUse`), so the
suite's elaboration recheck, which reads every program under `tests/`, would fail on it. It becomes a probe once the
model is right. It happens where a call that is part of a larger expression takes a view whose origin names a variable that
nothing uses later, `print(f(V[origin_of(a)](raw=1)))`. `var n = f(…)` is right. `main` has the same bug.
