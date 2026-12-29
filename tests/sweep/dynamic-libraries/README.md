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
5. **What is opened.** The path ends at its first zero byte (`er_nul*`).
   - With no `/`, it is the name of a library of the system, and never of a
     file in the working directory (`er_text_bare`, `er_path_file`). Letter
     case and spaces count.
   - With a `/`, it is the path of a file (`er_text_short`, `ow_dots`).
6. **The error** is an `Error` with the text `dlopen failed: `, then the path up
   to its zero byte with `: ` after it, then the reason. The first of these that holds:

   | when | reason |
   | --- | --- |
   | `flags`, as its lowest 32 bits, has another bit than 1, 2, 4, 8, 256 and 4096 | `invalid mode parameter`, with no path before it |
   | it has neither 1 nor 2 | `invalid mode for dlopen(): Invalid argument` |
   | no such library or file | `cannot open shared object file: No such file or directory` |
   | the path goes on after a file | `cannot open shared object file: Not a directory` |
   | a part of the path has more than 255 bytes | `cannot open shared object file: File name too long` |
   | a directory | `cannot read file data: Is a directory` |
   | a file of less than 64 bytes | `file too short` |
   | any other file that is no library | `invalid ELF header` |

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
   - Data such as `environ`, `stdout` and `signgam` have names too (`ck_c_data`),
     and macros such as `isfinite` and `assert` have none.
   - The name ends at its first zero byte, and is compared byte by byte
     (`ck_odd_names`). The empty name is not there.
8. **`h.check_symbol(name)`** is a `Bool`, whether the name is there, and raises
   nothing. `name` is a `String` that is passed by value: a literal and a
   `StaticString` convert, a `String` is copied, and `s^` moves it. A part of a text
   or a `t"…"` is `typeMismatch` (`ck_*`).

### How long it lasts

9. **`f = h.get_function[R](name)` refers to `h`** and only reads it, as a pointer to `h` does
   ([pointers](../pointers/README.md)). Its type,
   `_DLCallable[R, origin_of(h)]`, names `R` and the place of `h`.
   - `h` lives until the last use of `f` (`li_field_*`, `bw_order_two`,
     `bw_method_result`). `h^` before that use is `uninitializedUse`
     (`bw_move`, `bw_consume`, `bw_field_move`). A change of the list that
     holds `h` ends `f`: `invalidatedReference` (`li_list_append_live`).
   - Functions of two handles, or with two results, have different types:
     `typeMismatch` for an assignment or a list of both (`gf_fn_assign_*`,
     `gf_fn_list_handles`). Those of one handle go into a list, a dictionary, a
     tuple or a field (`gf_fn_list`, `ow_dict_functions`, `bw_struct_of_function`).
   - `h` may get a new library while `f` is alive, through `mut` and `swap`
     too: `f` stays the function that it was (`bw_assign*`, `bw_mut`, `bw_swap`,
     `mo_function_then_change`). Not in the call that takes `f`: `argumentExclusivity`
     (`bw_mut_with`, `bw_same_call`).
10. **The library closes when `h` dies**, and an assignment to `h` closes the one
    that was there. For these two libraries that changes nothing: the program needs
    them itself, so a function that was taken from one goes on working. What a C
    function keeps, such as the output of `puts` or the state of `rand`, is one and
    the same through every handle and `external_call` (`cb_puts_same_buffer`,
    `cb_family_rand`).
11. **The handle's own C calls** count for the agreement of kinds of `external_call`
    ([c-calls](../c-calls/README.md), point 4), with the table there (`ex_*`):

    | what the program uses | what the library calls |
    | --- | --- |
    | opening | `dlopen(Int, c_int) -> Int`, `dlerror() -> Int` |
    | the end of a handle | `dlclose(Int) -> c_int` |
    | `check_symbol`, `call`, `get_function` | `dlsym(Int, address) -> Int` |

12. None of this can run while the program is compiled: `failedEvaluation`
    (`ct_open`).
13. **Three more forms** are in the compiler that the manual does not name.
    - `h.get_symbol[T](name)` gives an `Optional[Pointer[T, origin_of(h)]]` to the
      data of that name, which can change it when `h` can change (`gs_*`).
    - `h.borrow()` gives a value that copies and has the same methods, but does not keep
      `h` alive. Its `get_function` takes the type of the function
      (`bo_borrow*`).
    - `OwnedDLHandle(unsafe_uninitialized=True)` opens nothing. Its `Bool` is
      `False`, and it finds the names of the program (`op_uninit_kw`,
      `cb_uninit_null`).

## Not recorded

- `get_errno()` after a library did not open. It depends on how the system
  searches.
- A path that leads to a file which starts as a library does, and the full path
  of a library, which differs between systems.
- Any other library. What there is depends on the machine.
- What closing a library does to a function when nothing else needs the
  library.

## Probes

`NAME.cases.json` lists the body of each probe, and the templates what they share.
`op_`, `pr_`, `fl_`, `er_` and `ow_` open; `ck_`, `bo_` and `at_` use the
handle; `li_` and `bw_` are about lifetimes, `ex_` about kinds, `md_` about
programs of several files, and `nm_`, `rt_` and `tr_` about names and types.
`gs_`, `bo_borrow*`, `op_uninit_kw` and `cb_uninit_null` are about point 13, which
the issue does not name. `mo_` is about several of these. The `gf_` and `cb_family_`
probes, and `cb_puts_same_buffer`, are in the other folder.

## Status

Steps 1 to 3 of the loop are done. The model does not have the feature yet, so
almost every probe is in `behind.json`.
