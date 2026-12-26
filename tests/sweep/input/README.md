# Feature: reading input

A part of the feature of #1821
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): how
a program reads a file, standard input and its arguments.
[with](../with/README.md) has the other part, the `with` statement, which
does not depend on this one.

The human decided on 2026-12-23 that the model reads input: files, standard
input and arguments. [What a run finds](../../../lean/MojoGrimoire/Core/System.lean)
and [the library's functions that use it](../../../lean/MojoGrimoire/Parse/InputSource.lean)
are in the model, but for [what is left](#what-is-left). A probe holds its input in the field `input`
([how](../../conformance/README.md#programs-that-need-an-input)).

## Rule

1. **Opening a file.** `open(path, mode)` gives a `FileHandle`. Both
   arguments are needed, `arityMismatch` otherwise (`rd_nomode`, `rd_noarg`).
   The path is a `String`, a literal, a part of a string or a `Path`
   (`rd_var_path`, `rd_path_obj`, `rd_path_slice`), and `rd_int_path` is
   none of them.
   - The mode is `"r"`, `"w"`, `"rw"` or `"a"`. Another one raises, before
     the file is looked for (`rd_badmode_missing`): `"rb"` is no mode.
   - `"w"`, `"rw"` and `"a"` first make the directories on the way to the file.
     Where a file has the name of one, the error is that of `mkdir`
     (`op_mkdir_errors`). Only `"r"` opens a directory (`op_modes_dir`).
   - `FileHandle` is a name of the prelude, and `FileHandle(path, mode)` opens a
     file too, but takes no `Path` (`op_handle_type`, `op_handle_init`,
     `op_handle_init_path`).
   - A handle cannot be copied, printed or looped over, and has no
     `readline` or `readlines` (`rd_copy_handle`, `rd_print_handle`,
     `rd_iter_file`, `rd_readline`, `rd_readlines`, `ft_*`). It closes when it dies.
     `close()` consumes it, so it is `f^.close()` (`rd_var`,
     `rd_close_noxfer`, `rd_close_then`).
   - In `with open(…) as f`, `__enter__` returns the handle itself and there
     is no `__exit__`, so by point 3 of the rule of `with` it closes when
     the block is left, and cannot be closed inside it (`rd_all`,
     `rd_with_close`).
2. **A handle is the file's bytes and a position.**
   - `read()` gives the text from the position to the end, and `""` at the
     end (`rd_twice`). `read(n)` gives at most `n` **bytes** (`rd_n`), and a
     negative `n` is as none (`rd_neg`). Two handles of one file have a
     position each (`rd_two_handles`).
   - The bytes must be valid UTF-8, or `read` raises, with the position
     already moved on. So `read(n)` raises when it cuts a character
     (`rd_bad_utf8`, `rd_split_char`, `rd_split_catch`). Nothing else is
     changed: `\r\n`, a zero byte and a byte order mark stay (`rd_crlf`,
     `rd_nul`, `rd_bom`).
   - `read_bytes()` gives a `List[UInt8]` (`rd_bytes`). `seek(n)` sets the
     position and returns it, a `UInt64`; past the end `read` gives `""`
     (`rd_seek`, `rd_seek_past`). `seek(n, SEEK_CUR)` counts from the position and
     `seek(n, SEEK_END)` from the end. These names of `std.os` are `UInt8`
     values, 1 and 2 (`rd_seek_end`, `op_seek_names`, `op_seek_name_type`). A
     position before the start raises (`op_seek_forms`).
   - A path is taken from the directory where the program runs
     (`rd_nested`).
   - `write_bytes(b)` and `write_all(b)` take a `Span` of bytes, to which a list converts
     and a text does not (`fb_wb*`, `fb_wa*`). On a file that is not open for writing,
     `write` does nothing, `write_all` raises an `IOError`, and `write_bytes` and
     `write_string` abort. `read(buffer)` fills a `MutSpan` of any numbers from its start,
     the lowest byte of each first, and gives the number of bytes read (`fb_rs*`, `rb_*`). A
     number that the file ends inside keeps its other bytes (`rb_partial`).
3. **`Path`** must be imported, `from std.pathlib import Path`
   (`rd_path_noimport`). A `String` or a literal converts to it
   (`pa_implicit`, `pa_implicit_var`). `p.read_text()` is `open(p, "r")` and
   `read()` (`rd_path_obj`). `/` puts one `/` between its sides, whatever
   they are, and none after one that ends the left side (`pa_join`).
   `name()`, `suffix()`, `==`, `<`, `hash` and `repr` work on the text
   (`pa_parts`, `pa_names`, `pa_order`, `pa_hash`, `pa_repr`): the suffix starts
   at the last dot of the name, unless that dot starts or ends it. `Path()` is
   the directory of the run (`pa_cwd`). `write_bytes(b)` writes the file (`fb_wb3`).
   `parts()` is `p.path.split("/")`, a list of views of the path, so `"/a"` gives an empty
   text first (`pt_*`). `exists()`, `is_file()` and
   `is_dir()` ask the file system (`rd_exists`).
4. **Errors.** The text of an error is `OPERATION PATH: REASON (os error N)`:

   | Case | Text | Probe |
   | --- | --- | --- |
   | no such file | `open no.txt: No such file or directory (os error 2)` | `rd_missing_catch` |
   | a file used as a directory | `open d/x: Not a directory (os error 20)` | `rd_notdir` |
   | a directory: it opens, and reading it fails | `read: Is a directory (os error 21)` | `rd_dir` |
   | a mode that is none | `open no.txt: invalid mode, expected one of "r", "w", "rw" or "a"` | `rd_badmode_missing` |
   | not UTF-8 | `read: invalid UTF-8 at byte index 1` | `rd_bad_utf8` |
   | a file where a directory is needed | `mkdir d/f.txt: File exists (os error 17)` | `op_mkdir_errors` |
   | a handle that only writes | `read: Bad file descriptor (os error 9)` | `op_modes_dir` |
   | a position before the start | `lseek: Invalid argument (os error 22)` | `op_seek_forms` |
   | not UTF-8, by `read_text` | `read in.txt: invalid UTF-8 at byte index 1` | `rd_bad_utf8_path` |

   - Everything that `open`, a `FileHandle`, `Path` and `std.os` do with files raises an
     `IOError` (`io_ty_*`). `cwd`, `Path.home`, `expanduser`, `getsize`, `realpath`, `input` and
     `std.tempfile` raise a plain `Error`, and so do the methods of a `NamedTemporaryFile`. In a `try` where nothing else
     raises, `e` has that type (`er_only_io_kind`), and it is an `Error`
     when something else can (`er_mix_raise`, `er_mix_kind`). In a function
     declared `raises` it becomes an `Error` with the same text
     (`er_fn_raises`, `er_reraise`).
   - An `IOError` is written as the texts of the table and copies implicitly. A program that
     names it imports it from `std.io` but cannot make one (`io_make*`). It has no fields, no
     `==`, and one method, `e.kind()`.
     `repr(e)` is `IOError(operation='open', path='no.txt', errno=2,
     kind=IOErrorKind.not_found, message='No such file or directory')`, without the
     `path` or the `errno` that the text does not name (`io_einval`, `io_utf8`).
   - `e.kind()` is an `IOErrorKind`, an enum (`io_kind_*`) with the cases `not_found` (number
     2), `permission_denied` (1 and 13), `already_exists` (17), `invalid_input` (22, and a
     mode that is none), `invalid_data` (not UTF-8), `interrupted`, `would_block`,
     `timed_out` and `uncategorized`, for every other number.
   - A function that opens a file must be declared `raises` (`rd_noraise`).
     An error that nothing catches makes the program fail (`rd_missing`).
5. **Standard input.** `input()` reads one line, and gives it without its
   `\n`. A `\r` stays (`in_crlf`), and a last line with no `\n` is a line
   (`in_nonl`).
   - `input(p)` first prints `p`, a `String`, with no newline
     (`in_prompt`, `in_prompt_int`).
   - With nothing left to read it raises an `Error` with the text `EOF`,
     after it has printed the prompt (`in_eof_catch`, `in_prompt_eof`). So a
     function that calls it must be declared `raises` (`in_noraise`).
   - It does not check the bytes, unlike `read()` (`in_badutf8`). That is
     probably a bug, see below.
   - Several calls in one expression read in the order of the operands
     (`in_two_args`, `in_two_prompts`). `open("/dev/stdin", "r")` goes on
     where `input()` stopped (`in_mix`). `/dev/null` has no bytes and keeps none, and its
     position is always 0 (`dn_*`, `dv_*`).
6. **Arguments.** `from std.sys import argv` is needed (`ar_noimport`).
   `argv()` is a `Span` of `StaticString` that cannot be changed (`ar_set`).
   The first is the name of the program as it was called, the rest are the
   arguments as they were given, empty ones too (`ar_some`, `ar_ix`).
   - An index past the end stops the program, as for any `Span`
     (`ar_range`), and a negative literal is `negativeIndex` (`ar_neg`).
   - An element compares with a literal, and gives a `String` by
     `String(…)` (`ar_eq`, `ar_string`).
7. `open` and `input` are names of the prelude, which a program can declare
   again (`rd_name_open`, `rd_name_input`), as #1597's rule says.
8. **Writing**, which 22 of the 797 public programs do. `"w"` empties the
   file or makes it, with its directories, `"a"` adds at its end, and `"rw"`
   keeps what is there and has one position for reading and writing
   (`wr_trunc`, `wr_dirs`, `wr_append`, `wr_rw`, `wr_rw_seek`). What is
   written can be read at once by another handle (`wr_read_while_open`).
   Writing to a handle of `"r"` does nothing and raises nothing
   (`wr_no_rmode`), also in a function of any writer that calls `w.write`, or in the
   `write_to` of a number with a point. `write_string` aborts there, and so does the
   `write_to` of any other value of the library (`ro_*`, `fw_rw*`). `write` takes any number of values that have a text and needs a
   handle that can change (`wr_open`, `wr_read_param`, `wr_rvalue`,
   `wr_not_writable`). `print(…, file=f)` prints to it, also through a handle that
   cannot change (`wr_print_file`, `wr_print_forms`, `wr_print_read_param`).
9. **`stdout` and `stderr`** must be imported from `std.sys` (`se_no_import`).
   - `print(…, file=stderr)` prints there, with `sep` and `end` as usual
     (`se_print`, `se_layout`). The names themselves cannot change, so `write` needs
     a variable that holds a copy: `var o = stdout` and `o.write(…)`
     (`se_write`, `se_write_rvalue`, `se_print_it`). `stdin` is a third value of their type
     and has no method that reads (`pf_si*`). A variable with one of these names hides it from its
     declaration to the end of the block (`pf_sh*`).
   - A `FileHandle` and the type of `stdout` conform to `Writer`, a `NamedTemporaryFile` does not
     (`fw_*`, `fb_nt4`). But `print(…, file=x)` takes only a file or an output, no other writer:
     anything else is a `typeMismatch`, after the errors in the values (`pf_pf*`, `fw_rw16`).
   - Text to `stdout` stands in order with what `print` prints. A `print` writes
     its line at once, but `o.write(a, b)` writes `a` before `b` gives its text, and
     each part of a text as soon as the value writes it, so what the `write_to` itself
     prints stands between them (`so_inside*`). The bytes of a character may come one by
     one (`fb_so5`, `pu_print`). The values that the call
     made die after the text, the last made first (`se_order`,
     `se_order_inside`, `se_order_made`, `se_deaths`).
10. **Changing files**, with functions of `std.os` that take a `Path` and raise.
    - `remove`, also named `unlink`, removes a file (`os_remove`, `os_errors`). A handle
      that is open keeps working (`os_open_handles`).
    - `mkdir` makes one directory and `rmdir` removes an empty one (`os_dirs`).
      `makedirs` makes those on the way too. An error on the way shows only in the
      last step. `exist_ok=True`, given by name, allows a directory that is there
      (`os_errors`, `os_makedirs_args`). `removedirs` goes on with the directories
      around the one it removed, until one is not empty (`os_dirs`).
    - `listdir` gives a `List[String]` of names (`os_list_one`), in the order of the
      file system, which no rule gives.
11. **`std.os.path`** has `exists`, `isfile`, `isdir` and `getsize`
    (`op_exists`, `op_kinds`, `op_getsize`), and functions that work on the text
    alone: `split`, `dirname`, `basename` and `join`, which starts again at a part
    that begins with `/` (`op_split`, `op_parts`). `join` takes no `Path`
    (`op_join_path`).
12. **With compile-time code** all of this works as without it: constants and
    parameters give paths, prompts, positions and values to write (`ct_open`,
    `ct_name`, `ct_param`, `ct_struct`, `ct_for_print`, `ct_whence`). A constant
    cannot read what surrounds the run. A call that may raise gives none
    (`ct_value`), and a value that asks for a file or for the arguments fails while
    it is computed (`ct_value_try`, `ct_value_exists`, `ct_value_argv`). One
    computed from the text of a path is a constant like any other
    (`ct_value_path`), and so is one whose function prints, also to `stderr`
    (`ct_value_print`, `ct_value_stderr`).
13. **A method named without a call**, as in `print(e.kind)`, is an error where it stands. As an
    argument it does not fit: `typeMismatch` where one function is meant, and no matching
    function or initializer where several are. Elsewhere it is an `unsupportedBoundMethod`,
    or an `ambiguousCall` if the type has several methods of that name (`mb_*`, `ua_*`, `x_*`).
    The value of `n += v.m` and the `sep` of a `print` are arguments too, but where the type
    of `n` lacks the method of the operator, that is the error (`ref_*`).
    An error in the signature of the method comes first (`ms_*`).
    `Path.parts(p)` is `p.parts()` (`pt_pq3`, `pq_*`).
14. **`stdout`, `stderr` and `stdin` are constants**: an assignment to one is an
    `immutablePlace`, `stdout^` a `transferFromConstant`, and a call of one a `missingMethod`
    (`so_*`, `k_*`).

## Checked on programs that the rule had not seen

A script that applies the rule wrote random programs that read files whole
and in parts, seek, open files that are missing, read lines of standard
input and use arguments, and predicted their output. It was right on
140 of 140 at the default level and on 40 of 40 at `-O0`.

## What is left

1. The text methods that nearly every such program calls next, such as
   `split`, are a feature of their own.
2. **What the model lacks:** a `write_to` that asks for the type of its writer (`fw_mt2`,
   #2056), and what the compiler does with a line of input that is not UTF-8
   (`in_badutf8`), which is a likely error of the compiler (#177). A program that aborts
   because a write failed is outside the subset. A list of more than one name in a directory
   and the size of a directory are too, since the file system decides them.
3. An element of `argv()` is a `String` in the model, so it can be appended to a
   list of them, which the compiler rejects (`ar_append_element`). It needs the
   views of a string (#1820).
4. **Outside the subset for good:** a path that leads out of the directory of the
   run and of `/tmp`, but for the devices `/dev/null` and `/dev/stdin`. The rights to a file
   are not checked. A line of input that is not UTF-8, and a move in a
   directory, are outside too.
5. **Left out of any probe:** what depends on the machine that records it. This is
   the text of `argv()[0]`, which depends on where the program was built; the order of
   the names in a directory that holds more than one; the size of a directory; and files
   of the machine itself, such as `/etc/hostname`, or `/proc/self/mem`, whose text
   cannot be read (`Input/output error (os error 5)`). And a new list as the buffer of
   `read`, which the compiler rejects like any new list for a view that changes its
   elements (#1225).

## Errors with no class yet

| Error | The compiler's message | Program |
| --- | --- | --- |
| a module that does not exist, as before `std.` was needed | unable to locate module 'sys' | `from sys import argv` |

## Left out: a likely compiler bug

`input()` gives a `String` that is not valid UTF-8 when the line is not, and
a loop over its characters reads past its end. The draft is
`docs/conformance/compiler-bugs/issue-1821-input-utf8.json`, for #177.

## Status

Steps 1 to 5 are done. A second script wrote 350 random programs that open files in
every mode, read, write, move, print to them, use paths, standard input and
arguments, and pass handles to functions. The model and the compiler print the
same and leave the same files on each that the model covers. A third script did
the same for `stdout`, `stderr`, `std.os` and `std.os.path`. The probes that
still disagree are in this folder's `behind.json`, each for one of the points of
[what is left](#what-is-left).
