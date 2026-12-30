# Feature: owned and borrowed file descriptors

A part of the feature *file descriptors, pipes and the constants of files*
(#2509) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
`FileDescriptor` owns the number of an open file, and `BorrowedFileDescriptor` is a
view of one. [file-descriptors](../file-descriptors/README.md) has the rule of the
number, of writing and of the order of output, which these probes share.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **`FileDescriptor`**, from `std.io`, owns a number. It is not in the prelude
   (`ow_no_import`).
   - `FileDescriptor(unsafe_raw_fd=r)` takes a raw one over, by that name only
     (`ow_positional`, `ow_unsafe_int`). Nothing checks that it is the only owner
     (`ow_close`, `xo_take_over_handle`).
   - `FileDescriptor(copy_borrowed=b)` opens a copy with a number of its own, the
     lowest free one from 3 on, also when 0 is free (`ow_dup_from_three`,
     `xo_dup_number_gap`). `b` is a borrowed one or converts to it
     (`ow_dup_handle`, `ow_dup_stdout`, `ow_dup_raw`, `xo_from_fd_field`). The two
     share the open file, with its position and its append flag, and each is closed
     by itself (`ow_dup_handle`, `file-descriptors/mr_dup_position`,
     `xo_dup_append`). A copy of a directory is one (`xo_dup_directory`). The error
     is that of `fcntl` (`ow_dup_closed`).
   - It has only `close()`, which may raise an `IOError`, and
     `unsafe_into_raw()`, which gives the raw one back and closes nothing. Both
     take the value, so the call is `f^.close()` (`ow_close_noxfer`:
     `implicitCopy`). It writes, reads and tells nothing itself (`ow_no_*`), but its
     field `_value`, the raw one, does (`ow_value`).
2. **It must be ended.** The type opts out of `Deinitable`, so
   [explicit-destruction](../explicit-destruction/README.md) says where a program
   loses it: `missingExplicitDestruction` (`ow_lost*`, `ow_branch_lost`,
   `ow_param_var_lost`, `ow_reassign`, `xo_discard_name`, `xo_early_return_lost`).
   - Any call that may raise while it is alive loses it, `close()` of another one
     and `open` too (`ow_dup_lost_by_raise`, `ow_raise_lost`, `xo_pair_two_try`), but
     for a `try` that ends it on each way out: a handler that goes on
     (`ow_dup_two_close`), one that ends it and raises again
     (`xo_except_close_raise`), or a `finally` (`xo_try_finally_close`,
     `xo_pair_locals_finally`).
   - After its end the name may get a new one (`xo_reopen_same_name`,
     `xo_loop_reopen`). A second end, by a loop too, is an `uninitializedUse`
     (`ow_close_twice`, `xo_close_in_loop`). In a method that takes `deinit self`, a
     `finally` cannot end a field if another field moved in the body
     (`xo_pair_uninit_self`), and a handler and the code after it can
     (`xo_pair_except`).
   - It moves and does not copy (`ow_copy`, `ow_copy_call`, `ow_move`,
     `ow_generic`, `xo_copyable_field`). A struct with such a field needs its own
     `__deinit__` or opts out too (`ow_field`, `ow_field_plain`,
     `ow_field_opts_out`). [Containers](../explicit-containers/README.md) of it end
     by `deinit_with` (`xo_list_of_owned`, `xo_optional_deinit_with`, `ow_list`,
     `xo_tuple`, `xo_dict_values`, `xo_optional_field_take`), and a closure can read
     it but not own it (`xo_closure_reads`, `xo_closure_owns`).
   - One made at compile time is no value for the run: `notMaterializable`
     (`ow_comptime`).
3. **`BorrowedFileDescriptor[origin]`**, a name of the prelude, is a view of a
   `FileDescriptor` or a `FileHandle`, which both convert to it
   (`bo_implicit_var`, `bo_param`, `xb_kw`, `xb_struct_infers_from_handle`).
   `stdout`, `stderr` and `stdin` are three values of it with a static origin.
   - It writes as a raw one does and has `isatty()`, and neither reads nor closes
     (`bo_no_read`, `bo_no_close`). Its field `_value` is the raw one, which does
     (`bo_stdin_value_read`). It copies as a number does, and makes none of itself
     (`xb_copy_call`, `xb_print_moves_file`; `xb_from_borrowed`: `noMatchingInit`).
   - It keeps its owner alive, a new handle too: that closes after the last use
     of the view (`bo_keeps_handle`, `bo_handle_temp_var`, `xb_owner_alive_by_view`,
     `bo_field_handle_dies`), and its `_value` does not (`xb_value_outlives`). When
     the owner has gone, the view is an `uninitializedUse` of the owner's name
     (`bo_after_close`, `bo_after_move`, `xb_var_field_after_owner`).
   - It holds the number, not the owner. If the owner is assigned again, the old file
     closes before the new one opens, so that the new one gets its number, and the
     view writes there (`xb_owner_reassigned`, `xb_reassigned_in_loop`,
     `xb_reassigned_used_before`).
   - The owner is borrowed for reading: `f.write` between two uses of the view is
     right (`file-descriptors/mr_borrowed_exclusive`), and both as arguments of one
     call an `argumentExclusivity` when the call changes `f` (`xb_exclusive`,
     `xb_exclusive_view`).
4. **Origins.** Two views of different owners have different types
   (`bo_list_two_files`, `bo_two_owners`, `bo_reassign_other_origin`,
   `xb_union_ternary`, `xb_ternary_owner_stdout`, `xb_optional_from_handle`).
   - A type that names both, `BorrowedFileDescriptor[origin_of(f, g)]`, takes a view
     or a handle of either, so it holds one of two files (`xb_union_from_view`,
     `xb_union_choose`, `xb_union_list`). It keeps both alive
     (`xb_union_keeps_both`, `xb_union_after_close`) and does not convert back
     (`xb_union_narrow`). A static view does not convert to the origin of a value,
     nor the other way (`xb_union_static_file`, `xb_var_param_reassign`,
     `xb_return_dead_owner`).
   - `BorrowedFileDescriptor[o](unsafe_from_raw=r)` makes one that nothing
     guards, and the origin must be written (`bo_unsafe_raw`,
     `bo_unsafe_raw_unbound`), whatever the place of the call expects
     (`file-descriptors/gn_view_of_number*`), also for a struct of
     the program (`file-descriptors/gn_own_view_of_number*`). A function `[o: ImmOrigin]` may name `o` in the type of a
     variable (`file-descriptors/gn_view_kept`, `gn_own_view_kept`, `gn_view_of_no_origin`), and a constant and a default
     value keep the origin (`file-descriptors/gn_default_view_and_owner`). A list needs it too: the
     element type of `List[BorrowedFileDescriptor]` is a `typeMismatch`, also for an empty list, as is that of any type
     that leaves its origin open (`file-descriptors/gn_open_element*`, `error-classes/pre_BorrowedFileDescriptor_list`). With `ImmStaticOrigin` it stands beside `stdout`
     (`xb_ternary_static`).
5. **`print(…, file=x)`** takes a borrowed one or what converts to it: an owner
   or a handle. A raw one, a number, `None`, an `Optional`, a list and a pipe are a
   `typeMismatch`, after the errors in the values (`ow_basic`, `xb_print_*`,
   `file-descriptors/rw_print_file`, `file-descriptors/rw_print_file_bad_value`,
   `file-descriptors/ar_print_file_wrong`). `sep` and `end` are as usual
   (`ow_print_forms`), and `flush=True` changes the open file
   ([point 6](../file-descriptors/README.md#rule)).

## Status

The model follows the rule (`lean/MojoGrimoire/Parse/DescriptorSource.lean`, `Parse/UngivenOrigins.lean`). The probes behind
fail by rules of structs with an origin that also fail for a struct of the program (#2501):

- `bo_traits`, `xb_ternary_static`: `comptime View = BorrowedFileDescriptor[ImmStaticOrigin]` names no type.
- `xb_union_origin`: neither does `comptime O = origin_of(f, g)` inside a function.
- `xb_closure_captures_view`: a closure cannot capture a view with the origin of a variable.
