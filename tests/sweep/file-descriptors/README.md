# Feature: file descriptors and pipes

A feature of the rule loop (#2509)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
program reads and writes by the number of an open file, and `std.os` joins two
numbers to a pipe. [file-constants](../file-constants/README.md) has the other
part of #2509, the names of flags and of kinds of files. This one adds to
[input](../input/README.md), which has the file handles and `stdout`, and to
[system-calls](../system-calls/README.md), which has the same calls without the
library.

In one sentence: a raw descriptor is only a number, an owned one must be ended
by the program, a borrowed one keeps its owner alive, and each write goes to the
system at once.

## Rule

This rule explains the recorded result of every probe in this folder.

**The names.** `RawFileDescriptor` and `BorrowedFileDescriptor` need no import.
`FileDescriptor` comes from `std.io`, and `Pipe` from `std.os` or
`std.os.process` (`ow_no_import`, `pi_no_import`, `pi_process_module`).
`std.io.file_descriptor` has the three types, and `std.io.file` the raw and the
owned one (`co_names_*`). No other module does (`co_names_wrong_module`,
`co_names_sys`, `pi_wrong_module`). A program may declare the names itself
(`co_names_own_*`, `pi_own_name`, `mo_own_pipe`), and a module may pass them on
(`mo_reexport`).

**The number.** An open file has the lowest number that is free. 0, 1 and 2
are standard input, output and error, so the first file has 3
(`cl_open_order`, `cl_handle_number_after_death`).

1. **`RawFileDescriptor(value: Int32 = 1)`**, a name of the prelude, holds a
   number and owns nothing (`rw_default`, `rw_kw`).
   - A literal converts to the `Int32`; an `Int`, a `UInt8` or a `Bool` does
     not: `noMatchingInit` (`rw_int`, `rw_uint8`, `mr_from_bool`). `1.0` is a
     `violatedConstraint` (`mr_from_float`).
     `RawFileDescriptor(f)` takes the number of a `FileHandle` (`rw_from_handle`),
     and not that of the other two types (`rw_from_owned`, `rw_from_borrowed`).
     Nothing converts to it without the call (`rw_handle_convert`).
   - It does not keep the file open. The handle dies after its last use, and
     what is written to the number then is lost, or goes to the file that has
     the number next (`rw_handle_dead`, `rw_from_temp_handle`, `mr_raw_of_temp`,
     `cl_number_reused`).
   - Its field `_value`, which `_raw()` gives too, is the `Int32`
     (`rw_value_type`, `rw_value_set`). `RawFileDescriptor(unsafe_unchecked_value=n)`
     takes a negative number as well (`rw_unchecked`).
   - It copies as a number does, and may be a constant, a parameter, a field, an
     element or a default value (`rw_copy`, `rw_move_then_use`, `rw_comptime`,
     `rw_parameter`, `rw_list`, `rw_dict`, `mr_default_argument`). It is a
     `Writer`, has no text, no `==` and no hash, and is no condition
     (`rw_traits`, `rw_string`, `rw_repr`, `rw_bool`, `rw_dict_key`).
   - A handle gives it as `f._get_raw_fd()` too, and has the owned one in its field
     `_fd` (`fh_get_raw`, `fh_fd_field`). `f.write_once(bytes)` is one write, which
     gives how many bytes it wrote or raises an `IOError` (`fh_write_once`).
2. **Writing** by a raw or a borrowed descriptor: `write_string(text)`,
   `write_bytes(span)` and `write(values…)`.
   - The descriptor must be a place that can change, though nothing in it does:
     `immutablePlace` for a parameter that is only read, a new value or the
     variable of a loop (`rw_write_immutable`, `rw_write_rvalue`,
     `rw_list_iter`, `bo_param_read_write`).
   - `write_bytes` takes what converts to a `Span` of `UInt8`, a list too, and
     no text (`rw_write_bytes`, `rw_write_bytes_text`). The bytes go out as they
     are (`rw_write_utf8_part`, `mr_utf8_parts`).
   - It writes where the open file stands. A handle, its numbers and the copies
     of an owner have one position together (`rw_from_handle`,
     `rd_rw_shared`, `ow_dup_handle`). Mode `"a"` goes to the end each time
     (`rw_append`, `or_two_files`).
   - **A write that fails is silent**: to a number that is not open, to a file
     open for reading only, to standard input (`rw_not_open`,
     `rw_read_only_write`, `cl_write_stdin`, `mr_borrowed_raw_number`). A
     `FileHandle` aborts there.
3. **Reading.** Only a raw descriptor has `read_bytes(buffer)`. It fills a
   `MutSpan` of `UInt8` from its start, with one read of the system, and gives
   the number of bytes, 0 at the end (`rd_file_kept`, `rd_slice`, `rd_stdin`).
   - The buffer is a list, an array or a part of one that can change, not a new
     one: `typeMismatch` (`rd_int_buffer`, `rd_const_buffer`, `rd_new_buffer`).
     The descriptor must be able to change (`rd_immutable_self`).
   - An error is an `IOError` with the text `read: REASON (os error N)`
     (`rd_not_open`, `rd_write_only`, `rd_directory`, `cl_read_stdout`).
   - `input()`, `open("/dev/stdin", "r")` and the number 0 read one after the
     other: `input()` takes its line and no more (`rd_stdin`,
     `rd_stdin_input_first`, `la_input_lines_then_raw`,
     `la_handle_stdin_then_raw`).
4. **`isatty()`** of a raw or a borrowed one is `False` for all that is no
   terminal, and for a number that is not open (`rw_isatty`, `bo_isatty`).
5. **`close()` and `fchdir()`** of a raw descriptor need nothing that can change
   (`cl_immutable`). `close` ends the number for every value that holds it: a
   second `close`, one of the handle too, is
   `close: Bad file descriptor (os error 9)`, and a handle that dies ignores that
   (`cl_twice`, `cl_raw_closes_handle`, `cl_handle_dies_closed`). If another file
   has the number by then, that file is closed (`cl_dead_handle_closes_other`).
   - `fchdir()` makes an open directory the working directory (`fc_basic`,
     `fc_there_and_back`). Its error for a file is number 20 (`fc_file`).
6. **`FileDescriptor`**, from `std.io`, owns a number. It is not in the prelude
   (`ow_no_import`).
   - `FileDescriptor(unsafe_raw_fd=r)` takes a raw one over, by that name only
     (`ow_positional`, `ow_unsafe_int`).
   - `FileDescriptor(copy_borrowed=b)` opens a copy with a number of its own, the
     lowest free one from 3 on, also when 0 is free (`ow_dup_from_three`). `b` is
     a borrowed one or converts to it (`ow_dup_handle`, `ow_dup_stdout`,
     `ow_dup_raw`). Each of the two is closed by itself: the
     other goes on (`ow_dup_handle`, `ow_dup_stdout`, `mr_dup_position`). The
     error is that of `fcntl` (`ow_dup_closed`).
   - It has only `close()`, which may raise an `IOError`, and
     `unsafe_into_raw()`, which gives the raw one back and closes nothing. Both
     take the value, so the call is `f^.close()` (`ow_close_noxfer`).
     It writes, reads and tells nothing itself (`ow_no_*`).
   - The type opts out of `Deinitable`, so
     [explicit-destruction](../explicit-destruction/README.md) says where the
     program must end it: `missingExplicitDestruction` (`ow_lost*`,
     `ow_branch_lost`, `ow_param_var_lost`, `ow_reassign`). Any call that may
     raise while it is alive loses it, `close()` of another one too
     (`ow_dup_lost_by_raise`, `ow_raise_lost`, `mr_close_error_then_lost`), but
     for a `try` that catches the error (`ow_dup_two_close`,
     `mr_close_both_try`). `exit` needs no end (`ar_exit_keeps`).
   - It moves and does not copy (`ow_copy`, `ow_copy_call`, `ow_move`,
     `ow_generic`). A struct with such a field needs its own `__deinit__` or
     opts out too (`ow_field`, `ow_field_plain`, `ow_field_opts_out`).
7. **`BorrowedFileDescriptor[origin]`**, a name of the prelude, is a view of a
   `FileDescriptor` or a `FileHandle`, which both convert to it
   (`bo_implicit_var`, `bo_param`). `stdout`, `stderr` and `stdin` are three
   values of it with a static origin.
   - It has the writing of point 2 and `isatty()`, and neither reads nor closes
     (`bo_no_read`, `bo_no_close`). Its field `_value` is the raw one, which does
     (`bo_stdin_value_read`).
   - It keeps its owner alive, a new handle too: that closes after the last use
     of the view (`bo_keeps_handle`, `bo_handle_temp_var`,
     `bo_field_handle_dies`). When the owner has gone, the view is an
     `uninitializedUse` of the owner's name (`bo_after_close`, `bo_after_move`).
   - Two views of different owners have different types (`bo_list_two_files`,
     `bo_two_owners`, `bo_reassign_other_origin`).
   - `BorrowedFileDescriptor[o](unsafe_from_raw=r)` makes one that nothing
     guards, and the origin must be written (`bo_unsafe_raw`,
     `bo_unsafe_raw_unbound`).
8. **`print(…, file=x)`** takes a borrowed one or what converts to it: an owner
   or a handle, but no raw one, no number and no pipe: `typeMismatch`, after the
   errors in the values (`ow_basic`, `rw_print_file`, `rw_print_file_bad_value`,
   `pi_print_file`, `ar_print_file_wrong`). `sep`, `end` and `flush` are as usual
   (`ow_print_forms`).
9. **Order of the output.** Each write is a call of the system.
   - `print`, `write*` on 1, on a copy of 1 and on `stdout` come out in the order
     in which the program makes them, with a part of a line too (`or_print_raw`,
     `or_print_no_newline`, `or_owned`). What C's `puts` holds back comes later
     (`or_c_puts`), what its `write` writes does not (`or_c_write`).
   - `write(a, b)` writes each part as its value gives it, so that a `print`
     inside a `write_to` stands between them (`or_write_parts`,
     `mr_write_long_then_inside`). `print` gathers its line first
     (`or_print_parts`), but a text longer than 4,096 bytes goes out as it comes
     (`mr_long_then_inside`), as for `print` without `file`.
   - The values that the call made die after the text, the last made first
     (`or_deaths`, `or_deaths_print`). `file=` is evaluated in its place among the
     arguments (`or_file_expression_order`).
   - `print` writes to the number 1, whatever that is. After
     `RawFileDescriptor(1).close()` it is lost, and a file that is opened next
     gets the number and what is printed (`or_closed_stdout`,
     `or_closed_stdout_reopen`, `mr_print_follows_number_one`). The other two
     likewise, a pipe included (`or_closed_stdin_reopen`, `la_stderr_reopen_raw`,
     `la_pipe_is_stdin`, `la_pipe_is_both`).
   - When the number 0 is closed, or not open for reading, `input()` raises an
     `Error` with the text `stream is not open`, after its prompt
     (`or_closed_stdin`, `mr_input_after_close`, `mr_stdin_write_only`). For a
     directory it is `EOF` (`mr_stdin_directory`).
10. **`Pipe(in_close_on_exec=True, out_close_on_exec=True)`**, from `std.os` or
    `std.os.process`, may raise. It owns two numbers, the lower to read from
    (`pi_basic`, `pi_args`, `pi_numbers_gap`).
    - `write_bytes(span)` puts bytes at the end, and `read_bytes(buffer)` takes
      at most as many as the buffer holds from the start, whatever pieces they
      were written in (`pi_split_reads`). A pipe holds 65,536 bytes
      (`pi_big`). Reading into no room gives 0 at once
      (`pi_empty_buffer_empty_pipe`).
    - `set_input_only()` closes the end to write to, and `set_output_only()` the
      one to read from. Called again they do nothing (`pi_neither`). Then the
      other method raises an `Error`, not an `IOError`:
      `Can not write from read only side of pipe` and
      `Can not read from write only side of pipe` (`pi_input_only`,
      `pi_output_only`, `pi_error_type`, `pi_error_kind`). An error of the system
      in `read_bytes` has its text and is an `Error` too (`pi_read_error`,
      `mr_repr_error_pipe_read`).
    - Once no number is left to write to it, reading gives what is left and then 0
      (`pi_input_only`, `pi_loop`, `pi_dup_write_end`).
    - Bytes written when no number is left to read from it end the program with a
      signal, which `try` does not catch (`pi_broken`, `mr_broken_print`,
      `mr_broken_in_try`). Writing no bytes does nothing (`pi_broken_empty`).
    - The fields `fd_in` and `fd_out` are of type `Optional[RawFileDescriptor]`,
      `None` once closed, and can be set (`pi_fields`, `pi_fields_set`,
      `pi_field_out_stdout`). Through `p.fd_out.value()` a program writes text
      (`pi_write_through_fd`), and through a borrowed one made of it it prints
      (`pi_print_through_fd`). None of these keeps the pipe alive
      (`pi_broken_print`).
    - `in_close_on_exec` and `out_close_on_exec` set the flag with which another
      program does not get the number. The files that `open` opens and the copies of
      an owned one have it too, and 0, 1 and 2 do not (`la_close_on_exec`, by C's
      `fcntl`).
    - It closes what is left when it dies (`pi_dies_after_last_use`, `pi_try`,
      `mr_pipe_field_closes`, `mr_pipe_reassign`), and moves but does not copy
      (`pi_move`, `pi_copy`). Its four methods need a value that can change
      (`pi_param_read*`, `pi_temp`). It is no `Writer`.
11. **Compile time.** A raw or an owned descriptor can be made of a number, and
    writing works, though its text is not part of the run (`ar_comptime_function`,
    `la_comptime_owned`, `ar_comptime_not_written`, `la_comptime_write_not_open`).
    All else is a `failedEvaluation`, also in a `try`: reading, closing, copying,
    `isatty`, `fchdir` and a pipe (`la_comptime_*`, `pi_comptime`). So is a
    negative number (`rw_comptime_negative`). An owned one is no value for the run:
    `notMaterializable` (`ow_comptime`).
12. **Sizes.** Each of the three types takes 4 bytes, and so does an `Optional` of
    it, since -1 stands for the empty one (`rw_sizes`, `ow_sizes`, `bo_sizes`,
    `rw_optional_unchecked`). A `Pipe` takes 8 (`pi_sizes`).
13. **Order of errors.** Errors of names and types come before a lost descriptor
    (`ar_two_errors_*`).

## Combined with

Branches, loops and `try` (`ow_branch_*`, `ow_loop`, `ow_try_finally`,
`ar_while_break`), fields, elements, tuples and dictionaries (`rw_field`, `rw_list`,
`rw_tuple`, `bo_field`, `pi_field`, `pi_list`), generic functions and writers of the
program's own (`rw_writer_param`, `mr_tee`, `pi_generic`), closures
(`ar_closure*`), destructors that write (`ar_struct_deinit*`), references that a
function returns (`la_borrow_*`), compile-time code (`ar_comptime_*`), C functions
(`ar_c_*`, `or_c_*`) and modules (`mo_*`).

## How the hypothesis changed

It had the three types, who closes and that `print` takes only a borrowed one, and
the probes confirmed those. They added what it did not say: a failed write is
silent, a copy shares the position and has a number from 3 on, `write` sends each
part by itself where `print` gathers a line, a pipe closes after its last use though
its numbers are still held elsewhere, a write that nobody can read ends the program,
and `print` follows the number 1 and not the first output.

## Not recorded

| What | Result |
| --- | --- |
| a negative number at run time, `RawFileDescriptor(-1)` or a literal past 2^31 - 1 | `ABORT:` with the place in the library, and an illegal instruction, as for any [abort](../file-system/README.md#not-recorded) |
| `write_string` or `write_bytes` of a `FileHandle` whose number is closed | the same, with `write() syscall failed` |
| reading an empty pipe while a number that writes to it is open, or writing more than 65,536 bytes that nobody reads | the program waits for ever |
| a write that fails, built with `-D ASSERT=all` | an assertion fails and the program stops; it is silent by default |
| `isatty()` of a terminal, run by hand | `True`. The recorder gives the program three pipes and no terminal |

A program that a broken pipe ends is recorded as `failed` with what it printed.

## Status

Steps 1 to 3 of the loop are done. The model does not follow the rule yet:
`behind.json` lists the probes on which it differs.
