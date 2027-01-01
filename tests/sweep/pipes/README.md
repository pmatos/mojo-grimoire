# Feature: pipes within one program

A part of the feature *file descriptors, pipes and the constants of files*
(#2509) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): `std.os`
joins two numbers to a pipe. [file-descriptors](../file-descriptors/README.md) has
the rule of the number, which these probes share. Pipes to another program are not
part of it.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **`Pipe(in_close_on_exec=True, out_close_on_exec=True)`**, from `std.os` or
   `std.os.process`, may raise a plain `Error` (`pi_no_import`,
   `pi_process_module`, `pi_wrong_module`, `xp_star`, `pi_no_raises`,
   `xp_typed_raises`). It owns the two lowest free numbers, the lower to read from,
   0 to 2 too (`pi_basic`, `pi_args`, `pi_numbers_gap`, `xp_two_numbers_free`).
   - The two arguments set the flag with which another program does not get the
     number. The files that `open` opens and the copies of an owned one have it too,
     and 0, 1 and 2 do not (`file-descriptors/la_close_on_exec`, by C's `fcntl`).
2. **`write_bytes(bytes)`** puts bytes at the end, and **`read_bytes(buffer)`** takes
   at most as many as the buffer holds from the start, whatever pieces they were
   written in (`pi_split_reads`, `xp_write_65536_bytes`). 65,536 bytes written at once
   fit (`pi_big`). Reading into no room gives 0 at once
   (`pi_empty_buffer_empty_pipe`).
   - Once no number is left to write to it, reading gives what is left and then 0
     (`pi_input_only`, `pi_loop`, `pi_dup_write_end`).
   - Bytes written when no number is left to read from it end the program with a
     signal, which `try` does not catch (`pi_broken`,
     `file-descriptors/mr_broken_print`, `file-descriptors/mr_broken_in_try`,
     `file-descriptors/xs_pipe_as_stdout_broken`). What the program wrote before
     stays, what C's `puts` holds is lost, and nothing is destroyed
     (`xp_signal_keeps_files`, `xp_puts_lost_by_signal`). Writing no bytes does
     nothing (`pi_broken_empty`). It does not matter who writes: C's `write`, `dprintf`
     and the system call do it too (`sg_*`).
   - What C's `puts` holds goes out when the program ends, also by an error or `exit`. If
     the number 1 is a broken pipe then, the program ends by the signal (`sg_c_puts_*`).
     An `abort` loses what C holds.
   - A copy of a number counts, for either end (`pi_dup_write_end`,
     `xp_reader_number_elsewhere`).
3. **`set_input_only()`** closes the end to write to, and **`set_output_only()`** the
   one to read from. Called again they do nothing (`pi_neither`). Then the
   other method raises an `Error`, not an `IOError`:
   `Can not write from read only side of pipe` and
   `Can not read from write only side of pipe` (`pi_input_only`,
   `pi_output_only`, `pi_error_type`, `pi_error_kind`). An error of the system
   in `read_bytes` has its text and is an `Error` too (`pi_read_error`,
   `xp_error_type_mixed`). One in `write_bytes` is silent
   (`xp_write_end_closed_silent`).
4. **The fields `fd_in` and `fd_out`** are of type `Optional[RawFileDescriptor]`,
   `None` once closed, and can be set, which closes nothing (`pi_fields`,
   `pi_fields_set`, `pi_field_out_stdout`, `xp_field_is_none`,
   `xp_set_field_leaks_old`). An owner can take a number over once its field is
   `None` (`xp_owner_of_end`). Through `p.fd_out.value()` a program writes text
   (`pi_write_through_fd`), and through a borrowed one made of it it prints
   (`pi_print_through_fd`, `xp_flush_into`). None of these keeps the pipe alive
   (`pi_broken_print`).
   - C takes the number of a pipe at its last use while the pipe is still open:
     `external_call["dup2", c_int](p.fd_out.value()._value, c_int(1))` sends the output
     into the pipe (`cf_dup_stdout`, `cf_one_end`, `cf_unsafe_value`). That is the rule for any
     argument of a C function that is a place ([c-calls](../c-calls/README.md), point 2). With
     `c_int(…)` around it, in a variable, or for a function of the program, the pipe is closed
     before the call (`cf_value_outside`, `cf_variable`, `cf_copied_raw`, `cf_function`).
   - `Pipe` itself calls C's `pipe` and `fcntl`, so a program that calls these in another
     way is a `conflictingSignature` (`c-calls/lc_pipe_*`, `cf_used_later`).
5. **A pipe closes the numbers in its fields when it dies**, after its last use,
   or when it is assigned again (`pi_dies_after_last_use`, `pi_try`,
   `file-descriptors/mr_pipe_reassign`). If another file has a number by then, that
   file is closed (`xp_handle_takes_number`, `xp_deinit_after_reuse`).
   - It moves and does not copy (`pi_move`, `pi_copy`, `xp_struct_copy`:
     `uncopyableField`), and can be a field, an element or in an `Optional`, which
     closes it (`pi_field`, `xp_struct_plain`, `xp_list_use`,
     `xp_dict_and_optional`). A loop over a list of pipes is a
     `violatedConstraint` (`xp_list_loop`).
   - Its four methods need a value that can change (`pi_param_read*`, `pi_temp`).
     It is no `Writer`, `print(file=p)` is a `typeMismatch`, and it has no `close`,
     no text, no `==` and no `with` (`pi_print_file`, `pi_no_*`, `pi_traits`,
     `xp_equal`, `pi_with`).
6. It takes 8 bytes, and its `Optional` 12 (`pi_sizes`, `xp_optional_sizes`).

## Not recorded

Reading an empty pipe while a number that writes to it is open waits for ever, and
so does writing to a full one, also of what C holds when the program ends. How much fits depends on the sizes of the pieces.
There are 16 pages of 4,096 bytes, and a piece, or what is left of it after whole
pages, that does not fit in the rest of the last page starts a new one. So 65,536
bytes fit in pieces of 1 or 4,096 bytes, but 64,000 in pieces of 100 and 45,066 in
pieces of 4,097 (measured with the system's own calls). A
program that a broken pipe ends is recorded as `failed` with what it printed.

## Status

The model follows the rule (`lean/MojoGrimoire/Core/Pipes.lean`, `Parse/DescriptorSource.lean`). One probe is behind, by a
rule of views that also fails for a function of the program (#2501):

- `pi_read_not_mut_buffer`: a view of a text's bytes is passed for a `MutSpan`.
