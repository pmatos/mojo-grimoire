# Feature: the constants of files

A part of the feature *file descriptors, pipes and the constants of files*
(#2509) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)); see
[file-descriptors](../file-descriptors/README.md) for the other part. It adds
the constants of `std.stat` to the functions that
[file-system](../file-system/README.md) has.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **Names and values**, those of Linux (`co_open_values`, `co_stat_values`).

   | Module | Names and values |
   | --- | --- |
   | `std.io.file` | `O_RDONLY` 0, `O_WRONLY` 1, `O_RDWR` 2, `O_CREAT` 64, `O_TRUNC` 512, `O_APPEND` 1024, `O_CLOEXEC` 524288 |
   | `std.stat` | `S_IFMT` 61440, `S_IFSOCK` 49152, `S_IFLNK` 40960, `S_IFREG` 32768, `S_IFBLK` 24576, `S_IFDIR` 16384, `S_IFCHR` 8192, `S_IFIFO` 4096 |

   - `std.stat.stat` has the second row too (`co_stat_stat_module`). No other module
     has any of them, not `std.io` and not `std.os` (`co_open_from_io`,
     `co_open_from_os`, `co_stat_from_os`). There is no `O_EXCL` and no `S_IRUSR`
     (`co_open_excl`, `co_stat_missing`). `std.io.file` has `SEEK_SET` and
     `SEEK_END`, but not `SEEK_CUR` (`co_seek_io_file`, `co_seek_with`).
   - Without an import they are `unknownVariable` (`co_open_no_import`,
     `co_stat_no_import`). `import`, `as`, `*` and a name after a dot work as for
     any other name of the library (`co_open_star`, `co_open_dotted`,
     `co_open_alias`, `co_stat_dotted`, `co_stat_module_as`). A module of the
     program that is named `stat` is another one
     (`file-descriptors/mo_module_named_stat`).
2. **Types.** `O_RDONLY`, `O_WRONLY`, `O_RDWR` and all of `std.stat` are literals.
   They convert to every number type, as `1` does (`mr_open_literals`,
   `co_open_int32`, `co_open_float`, `co_stat_arith`), and wrap where the type is too
   small (`co_stat_int16`). `O_CREAT`, `O_TRUNC`, `O_APPEND` and `O_CLOEXEC` are
   `Int` values, which convert to no other type: `typeMismatch`
   (`co_open_int32_implicit`, `mr_open_trunc_int32`, `mr_open_append_uint`,
   `mr_open_cloexec_uint32`, `mr_open_creat_float`).
   - An operation on literals gives a literal (`xc_literal_ops`), and one with an
     `Int` gives an `Int`, also in a `comptime` name (`mr_open_mixed`,
     `mr_open_mixed_int32`, `xc_comptime_mixed`).
   - `case S_IFREG:` in a `match` binds a new name and so fits everything
     (`xc_match`).
   - A variable that holds one is an `Int`, and so is an element of a list or a key
     (`co_open_types`, `co_stat_types`, `co_stat_list`).
   - They are constants: they serve as parameters, lengths and conditions of a
     `comptime if` (`co_open_parameter`, `co_stat_comptime`), an assignment to one is
     an `immutablePlace` (`co_open_assign`, `co_stat_assign`), and a variable may
     hide one (`co_open_shadow`).
   - A name that a struct, a trait or a function declares inside itself, also on the line of
     its `def` (`kc_oneline_*`), hides the constant only there: `K.S_IFREG` is that of `K`, and `S_IFREG` the library's. The
     same name declared for the whole file is a `duplicate` (`kc_*`).
3. **`S_ISREG(mode)`** and its like take one value of any `Intable` type, also as
   `mode=`, and call its `__int__` (`co_stat_function_kw`,
   `co_stat_function_own`). A `Float64` and a `Bool` are such types, a text is a
   `typeMismatch` (`co_stat_function_float`, `co_stat_function_types`,
   `co_stat_function_text`). Each is `mode & S_IFMT == KIND`, so exactly one of them
   holds for each kind, and none for 0 (`co_stat_functions`). What `stat` gives
   can be taken apart with the same names (`co_stat_file`,
   `mr_stat_modes_of_files`).
4. **Use.** They serve C's `open` and the system's `openat`
   (`co_open_call_append`, `mr_open_syscall`). The library calls C's `open` too,
   with `num_fixed_args=2`. A program that opens files both ways must say the
   same, or its call is a `conflictingSignature` (`co_open_call_make`,
   `mr_open_call_make`).

## Status

The model follows the rule (`lean/MojoGrimoire/Parse/FileConstants.lean`). No probe is behind.
