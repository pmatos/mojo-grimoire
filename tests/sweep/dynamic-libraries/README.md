# Feature: a C library loaded while the program runs

A feature of the rule loop (#2506)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`OwnedDLHandle`, which opens a shared library by its name, tells whether the
library has a function, and calls it. This folder is about the handle: how it
opens a library, what it finds there and how long it lasts. The other half,
[dynamic-calls](../dynamic-calls/README.md), is about the calls, `call` and
`get_function`. What each C function does is in
[c-functions](../c-functions/README.md) and [c-library](../c-library/README.md).
It combines with settled rules: a type that moves and does not copy,
destruction, pointers and their origins, calls that raise, and calls with any
number of `read` arguments.

In one sentence: a handle is an owner that opens and closes a library, and a
name that is looked up in it gives a C function that is called as
`external_call` calls one, but nothing about the function is known before the
program runs.

The probes open `libm.so.6`, the math library, and `libc.so.6`, the C library.
Which names these two have is that of glibc 2.44 on x86-64, the version on which all the probes were recorded. Another
version may have other names.
Both are always there, and both belong to every program.

## Rule

### Names

1. `OwnedDLHandle`, `RTLD` and `default_rtld` must be imported from `std.ffi`,
   `unknownVariable` otherwise. They follow the rules of any import and of any
   type (`nm_*`, `md_*`).
   - `RTLD` has five constants: `LAZY` 1, `NOW` 2, `LOCAL` 0, `GLOBAL` 256 and
     `NODELETE` 4096. Any other name is `unknownAttribute`, and it makes no value
     (`rt_values`, `rt_noload`, `rt_make`). `default_rtld` is 258, and
     `DEFAULT_RTLD` its old name (`rt_default*`).
   - `LAZY` and `NOW` are number literals, which convert to an `Int32` or a
     `Float64`. The others and `default_rtld` are of the type `Int` and do not
     (`mo_flag_*`).
   - **A program may use the names of the library's own text** for something else, `PathLike`,
     `_DLCallable` and `_DLHandle` among them, and the handle works as before (`on_*`).
   - A struct of the program around a handle may ask for types in its signatures, in any order (`st_*`).
2. **The type** is `Movable`, `Boolable` and `Deinitable`, and nothing else:
   not `Copyable`, `Writable`, `Equatable`, `Hashable` or `Defaultable`, and it
   does not fit in registers (`tr_*`). So a second owner is `implicitCopy`,
   `print(h)` is `notPrintable`, and `h == h`, `h("abs")`, `for x in h` and
   `with … as h` are `missingMethod` (`li_copy`, `at_*`). `Bool(h)` is `True`
   for every handle that opened, and `if h` works, but
   `h and g` needs a copy (`bo_*`).
   - It has the methods `check_symbol`, `call` and `get_function`. No name
     of C is a member: `h.abs(…)` is `unknownAttribute`, and so are `close` and
     `handle` (`at_function_name`, `at_close`, `at_handle`). Without its call, a
     method is `unsupportedBoundMethod`, and `h.call["floor", Float64]` is
     `typeMismatch` (`ck_bound`, `gf_bound*`, `ca_bound*`).

### Opening

3. **`OwnedDLHandle(path, flags)`** takes anything that is `PathLike`: a text
   literal, a `StaticString`, a part of a text, a `String`, a `Path`, or a type
   of the program with `__fspath__`, which is called once (`op_*`,
   `ow_own_path`). A `t"…"` is not (`op_tstring`). The path is borrowed: a
   variable keeps its text. `flags` is an `Int` and may be left out. Both may
   have their names, and run in the order in which they are written
   (`er_order*`). Other arguments are `noMatchingInit`, but a number with a
   point is `violatedConstraint` (`op_float`, `op_flags_float`), and a text does
   not convert to a handle: `typeMismatch` (`op_implicit*`).
   - It raises, so `raisingCall` where nothing may (`op_noraise*`). It opens
     also when nothing uses the handle (`op_unused`, `op_discard`).
4. **`OwnedDLHandle()` and `OwnedDLHandle(flags)`** open the program itself with
   every library that belongs to it: the names of both libraries are there, and
   `main` is not (`pr_*`, `ck_m_process`). An empty path does the same (`pr_empty_name`).
   - The program's libraries are more than these two: the names of Mojo's own
     run-time library and of C++'s are there too (`sy_program_more`).
   - **A function that the program exports** is found when one of its
     libraries has a function of the same name, and is then called in place of
     the library's. So a program that exports its own `floor` gets it
     from `OwnedDLHandle()`, and C's from `OwnedDLHandle("libm.so.6")`
     (`sy_export_*`). Under another name it is not found (`sy_exported*`), nor
     is a function that is not exported (`sy_no_export`).
5. **What is opened.** The path ends at its first zero byte (`er_nul*`).
   - With no `/`, it is the name of a library of the system, and not of a
     file in the working directory, even when that is called `libm.so.6`
     (`er_text_bare`, `er_path_file`, `dt_own_libm`). Letter case and spaces
     count. `.` and `..` are directories of the system's (`dt_dot`, `dt_dotdot`).
   - The variable `LD_LIBRARY_PATH`, as it was when the program started, lists
     directories with `:` between them that come first, and an empty part of the list is
     the working directory. An error about a file found there names its path:
     for `t.so`, `d/t.so` with the part `d`, and `t.so` with an empty one (`dt_ldpath*`). An empty variable lists none
     (`dt_ldpath_none`), and a later `setenv` changes nothing (`dt_ldpath_set`).
   - With a `/`, it is the path of a file (`er_text_short`, `ow_dots`). In it
     `$ORIGIN`, `$LIB` and `$PLATFORM`, with or without `{}`, stand for
     directories of the system's, and not for themselves. The error has them
     as they were written. Any other `$` is a character (`dt_dollar*`).
6. **The error** is an `Error` with the text `dlopen failed: `, then the path up
   to its zero byte with `: ` after it, then the reason. The first of these that holds:

   | when | reason |
   | --- | --- |
   | `flags`, as its lowest 32 bits, has another bit than 1, 2, 4, 8, 256 and 4096 | `invalid mode parameter`, with no path before it |
   | it has neither 1 nor 2 | `invalid mode for dlopen(): Invalid argument` |
   | no such library or file | `cannot open shared object file: No such file or directory` |
   | the path goes on after a file | `cannot open shared object file: Not a directory` |
   | a part of the path has more than 255 bytes, or the whole more than 4,095 | `cannot open shared object file: File name too long` |
   | a directory | `cannot read file data: Is a directory` |
   | a file of less than 64 bytes | `file too short` |
   | a file that does not start with the four bytes `\x7fELF` | `invalid ELF header` |
   | a file that does, and is no library of this system | a reason for each part of its header (below) |

   The header is read in this order (`dt_elf_*`), and a file that passes is
   not recorded. The fifth byte is not 2: `wrong ELF class: ELFCLASS32`. The sixth is
   not 1: `ELF file data encoding not little-endian`. The seventh is not 1: `ELF file
   version ident does not match current one`. The eighth is no known system: `ELF
   file OS ABI invalid`. One of the tenth to the sixteenth is not 0: `nonzero padding
   in e_ident`. Then the version is not 1: `ELF file version does not match
   current one`. Another machine: the text of the third row. Neither a library nor
   a program: `only ET_DYN and ET_EXEC can be loaded`.

   The program itself has no path, so its second error is
   `dlopen failed: invalid mode for dlopen(): Invalid argument`
   (`fl_*`, `er_*`, `ow_*`, `pr_flags_*`). The other bits change nothing for these two
   libraries. With bit 4 a library that is not there is still the third error
   (`ow_missing_noload`).

### Looking a name up

7. **What a library has.** A handle finds the names of its library and of the
   libraries that this one needs. The math library needs the C library: so
   `libm.so.6` has `strlen`, and `libc.so.6` has not `floor` (`ck_*`).
   - The C library has every C function of [c-library](../c-library/README.md) but
     those that only the math library has, and **but `atexit`**, which is part of the
     program and not of the library (`ck_c_none`). `copysign`, `frexp`, `ldexp`,
     `modf`, `scalbn`, `isnan`, `isinf` and `finite` are in both, `nan` in the math
     library alone (`ck_m_in_c`, `ck_c_memory`).
   - Names that the libraries keep only for old programs are not there:
     `cfree`, `stime`, `sys_errlist`, `pow10`, `__exp_finite` (`sy_old_c`,
     `sy_old_m`). A listing of the library's symbols shows them with one `@`.
   - Data such as `environ`, `stdout` and `signgam` have names too (`ck_c_data`),
     and macros such as `isfinite` and `assert` have none.
   - The name ends at its first zero byte, and is compared byte by byte
     (`ck_odd_names`). The empty name is not there.
8. **`h.check_symbol(name)`** is a `Bool`, whether the name is there, and raises
   nothing, nor does it change `get_errno()` (`sy_errno_kept`). `name` is a `String` that is passed by value: a literal and a
   `StaticString` convert, a `String` is copied, and `s^` moves it. A part of a text
   or a `t"…"` is `typeMismatch` (`ck_*`).

### How long it lasts

9. **`f = h.get_function[R](name)` refers to `h`** and only reads it, as a pointer to `h` does
   ([pointers](../pointers/README.md)). Its type,
   `_DLCallable[R, origin_of(h)]`, names `R` and the place of `h`.
   - `h` lives until the last use of `f` (`li_field_*`, `bw_order_two`,
     `bw_method_result`), and closes right after it, before the result is
     printed (`lf_discard_deinit`).
   - Once `h^` has given the library to another owner, `f(…)`, `[f]` and `(f, 1)`
     are `uninitializedUse` (`bw_move`, `bw_consume`, `bw_field_move`, `lf_moved_offset`,
     `lf_moved_list`, `lf_moved_tuple`). A copy, `_ = f` and `ref r = f` are
     `partiallyDestroyed` (`lf_moved_copy`, `lf_moved_discard`, `lf_moved_ref`), and
     `type_of(f)` is no use (`lf_moved_type_of`). A new value in `h` makes `f` usable again
     (`lf_moved_back`). `_ = h^` and `h^` for an argument that only reads, also of
     `h.call` and of `f` itself, give it to nobody: `h` stays as it is
     (`bw_discard*`, `lf_moved_in_*`).
   - A change of the list, dictionary or `Optional` that holds `h` ends `f`:
     `invalidatedReference` (`li_list_append_live`, `lf_list_pop_live`,
     `lf_dict_change`, `lf_optional_*`).
   - Functions of two handles, or with two results, have different types:
     `typeMismatch` for an assignment, a list or a conditional with both (`gf_fn_assign_*`,
     `gf_fn_list_handles`, `lf_ternary_handles`). Those of one handle go into a list, a
     dictionary, a tuple or a field (`gf_fn_list`, `ow_dict_functions`,
     `bw_struct_of_function`), but not into a field of the struct that holds `h`,
     whose type cannot name that place (`lf_own_function_field`).
   - `h` may get a new library while `f` is alive, through a pointer, `mut`, `swap` and
     a subscript too: `f` stays the function that it was (`bw_assign*`, `bw_mut`,
     `bw_swap`, `mo_function_then_change`, `lf_pointer_store`, `lf_*_store`).
     Not in the call that takes `f`: `argumentExclusivity` (`bw_mut_with`,
     `bw_same_call`). An argument of `h.call` or `h.check_symbol` may do it, and the name is then looked
     up in the new library (`lf_call_changes_handle`, `lf_name_changes_handle`).
10. **The library closes when `h` dies.** For a library that `h = …` replaces, that
    is after the last use of it *before* the assignment, and `f` does not
    hold it back: it can close before the new one opens, with `f` still to be called
    (`lf_assign_*`). A store through a pointer, a `mut` argument or a subscript
    closes the old library when it stores (`lf_pointer_store_deinit`,
    `lf_assign_mut`, `lf_store_uses`). When the new one does not open, `h` keeps
    the old (`li_assign_no`, `lf_assign_raises`).
    - For these two libraries closing changes nothing: the program needs
      them itself, so a function that was taken from one goes on working. With a
      library that nothing else needs, such a call ends the program:
      [a likely compiler bug](../../../docs/conformance/compiler-bugs/issue-2506-closed-library.json).
    - What a C function keeps, such as the output of `puts` or the state of `rand`, is one
      and the same through every handle and `external_call` (`cb_puts_same_buffer`,
      `cb_family_rand`, `cl_rand_shared`, `cl_strtok_shared`), and closing keeps
      `get_errno()` (`sy_errno_after_close`).
11. **The handle's own C calls** count for the agreement of kinds of `external_call`
    ([c-calls](../c-calls/README.md), point 4), with the table there (`ex_*`, `kd_*`).
    An empty list of handles has their end too (`kd_list_empty`), and a handle that
    is not opened in code that can run has nothing (`kd_never_open`). C functions called
    by name through a handle count for nothing, not even `dlsym` (`kd_call_dlsym`).

    | what the program uses | what the library calls |
    | --- | --- |
    | opening | `dlopen(Int, c_int) -> Int`, `dlerror() -> Int` |
    | the end of a handle | `dlclose(Int) -> c_int` |
    | `check_symbol`, `call`, `get_function`, `get_symbol` | `dlsym(Int, address) -> Int` |

12. None of this can run while the program is compiled: `failedEvaluation`
    when it is reached (`ct_open`, `ct_unreached`).
13. **Three more forms**, which the issue does not name. The library's reference
    has the first two.
    - `h.get_symbol[T](name)` gives an `Optional[Pointer[T, origin_of(h)]]` to the
      data of that name, which can change it when `h` can change, and keeps `h` alive (`gs_*`).
      `name` is a part of a text, unlike that of `check_symbol`, or a `cstr_name=`.
    - `h.borrow()` gives a value that copies and has the same methods, but does not keep
      `h` alive (`bo_borrow_keeps`). It has no `==` (`bo_equal`). Its `get_function` takes
      the type of the whole function, `def(…) thin abi("C") -> …`, and any other type is
      `violatedConstraint` (`bo_result_*`). It raises nothing (`bo_noraise`): a name that
      is not there ends the program as one of `call` does. After its `close()`, its
      `Bool` is `False` (`bo_close`).
    - The data of a name are one through every handle, and a change of them stays
      when the handle closes (`gs_same`, `gs_over_handles`).
    - `OwnedDLHandle(unsafe_uninitialized=True)` opens nothing. Its `Bool` is
      `False`, and it finds what `OwnedDLHandle()` finds (`op_uninit_kw`,
      `cb_uninit_null`, `bo_overload_uninit`).

## Not recorded

- `get_errno()` after a library did not open. It depends on how the system
  searches.
- The full path of a library, which differs between systems, and a name with no
  `/` that is a directory of the system's, but for `.` and `..`.
- A program that has other kinds than the handle's own calls where only the
  optimizer knows that no handle was opened, as with an empty `Optional[OwnedDLHandle]`:
  `-O0` rejects it and `-O3` does not, as in [c-calls](../c-calls/README.md#not-recorded).
- Any other library. What there is depends on the machine.
- What closing a library does to a function when nothing else needs the
  library.

## Probes

`NAME.cases.json` lists the body of each probe, and the templates what they share.
`op_`, `pr_`, `fl_`, `er_`, `ow_` and `dt_` open; `ck_`, `sy_`, `bo_` and `at_` use the
handle; `li_` and `bw_` are about lifetimes, `md_` about programs of several
files, `ct_` about code that runs at compile time, and `nm_`, `rt_` and `tr_` about names and types.
`on_` has programs with names that the library's text has too.
`gs_`, `bo_borrow*`, `bo_overload_uninit`, `op_uninit_kw` and `cb_uninit_null` are about point 13, which
the issue does not name. `mo_` is about several of these. The other folder has the `gf_`, `cl_`
and `cb_family_` probes, `cb_puts_same_buffer`, more on lifetimes in `lf_`, the kinds
of point 11 in `ex_` and `kd_`, and programs with two errors in `tw_`.

## Tested by prediction

A second agent wrote 200 probes against the first version of this rule, each with its
prediction. They corrected points 4 to 7, 9 and 10: exported functions, names
kept for old programs, `LD_LIBRARY_PATH`, `$ORIGIN`, long paths, files that start
like a library, uses after a move, and when a replaced library closes.

## Status

The model has the feature (`MojoGrimoire.Parse.dynamicSource`,
`MojoGrimoire.Core.Dynamic`, `MojoGrimoire.Interp.callLibrary`). It agrees on every probe here but one:
`reflect` gives a type with an origin parameter another name (`on_callable_name`, #2501), as for any such
struct. What some probes of the [other folder](../dynamic-calls/README.md#status) still need stands there.
Outside the subset, by the scope of the issue, are the user's own libraries, and other
libraries of the system.
