# Feature: reading input

A part of the feature of #1821
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): how
a program reads a file, standard input and its arguments.
[with](../with/README.md) has the other part, the `with` statement, which
does not depend on this one.

**Whether the model reads input is not decided.** This page has the rule,
and [what a model of it would need](#what-the-model-would-need). A probe
cannot hold a file, standard input or arguments yet. So the probes here are
those that need none: programs that are rejected, or that open a file that
is not there. The others, named in *italics* below, are in the project's
files, `input/probes/`, each with its input and its recorded result.

## Rule

1. **Opening a file.** `open(path, mode)` gives a `FileHandle`. Both
   arguments are needed, `arityMismatch` otherwise (`rd_nomode`, `rd_noarg`).
   The path is a `String`, a literal, a part of a string or a `Path`
   (*rd_var_path*, *rd_path_obj*, *rd_path_slice*), and `rd_int_path` is
   none of them.
   - The mode is `"r"`, `"w"`, `"rw"` or `"a"`. Another one raises, before
     the file is looked for (`rd_badmode_missing`): `"rb"` is no mode.
   - A handle cannot be copied, printed or looped over, and has no
     `readline` or `readlines` (`rd_copy_handle`, `rd_print_handle`,
     `rd_iter_file`, `rd_readline`, `rd_readlines`). It closes when it dies.
     `close()` consumes it, so it is `f^.close()` (*rd_var*,
     `rd_close_noxfer`, `rd_close_then`).
   - In `with open(…) as f`, `__enter__` returns the handle itself and there
     is no `__exit__`, so by point 3 of the rule of `with` it closes when
     the block is left, and cannot be closed inside it (*rd_all*,
     `rd_with_close`).
2. **A handle is the file's bytes and a position.**
   - `read()` gives the text from the position to the end, and `""` at the
     end (*rd_twice*). `read(n)` gives at most `n` **bytes** (*rd_n*), and a
     negative `n` is as none (*rd_neg*). Two handles of one file have a
     position each (*rd_two_handles*).
   - The bytes must be valid UTF-8, or `read` raises, with the position
     already moved on. So `read(n)` raises when it cuts a character
     (*rd_bad_utf8*, *rd_split_char*, *rd_split_catch*). Nothing else is
     changed: `\r\n`, a zero byte and a byte order mark stay (*rd_crlf*,
     *rd_nul*, *rd_bom*).
   - `read_bytes()` gives a `List[UInt8]` (*rd_bytes*). `seek(n)` sets the
     position and returns it; past the end `read` gives `""` (*rd_seek*,
     *rd_seek_past*, *rd_seek_end*).
   - A path is taken from the directory where the program runs
     (*rd_nested*).
3. **`Path`** must be imported, `from std.pathlib import Path`
   (`rd_path_noimport`). A `String` or a literal converts to it
   (`pa_implicit`, `pa_implicit_var`). `p.read_text()` is `open(p, "r")` and
   `read()` (*rd_path_obj*). `/` puts one `/` between its sides, whatever
   they are, and none after an empty one (`pa_join`); `name()`, `suffix()`
   and `==` work on the text (`pa_parts`). `exists()`, `is_file()` and
   `is_dir()` ask the file system (*rd_exists*).
4. **Errors.** The text of an error is `OPERATION PATH: REASON (os error N)`:

   | Case | Text | Probe |
   | --- | --- | --- |
   | no such file | `open no.txt: No such file or directory (os error 2)` | `rd_missing_catch` |
   | a file used as a directory | `open d/x: Not a directory (os error 20)` | *rd_notdir* |
   | a directory: it opens, and reading it fails | `read: Is a directory (os error 21)` | *rd_dir* |
   | a mode that is none | `open no.txt: invalid mode, expected one of "r", "w", "rw" or "a"` | `rd_badmode_missing` |
   | not UTF-8 | `read: invalid UTF-8 at byte index 1` | *rd_bad_utf8* |
   | the last, by `read_text` | `read in.txt: invalid UTF-8 at byte index 1` | *rd_bad_utf8_path* |

   - `open` and `read` raise an `IOError`. In a `try` where nothing else
     raises, `e` has that type (`er_only_io_kind`), and it is an `Error`
     when something else can (`er_mix_raise`, `er_mix_kind`). In a function
     declared `raises` it becomes an `Error` with the same text
     (`er_fn_raises`, `er_reraise`).
   - A function that opens a file must be declared `raises` (`rd_noraise`).
     An error that nothing catches makes the program fail (`rd_missing`).
5. **Standard input.** `input()` reads one line, and gives it without its
   `\n`. A `\r` stays (*in_crlf*), and a last line with no `\n` is a line
   (*in_nonl*).
   - `input(p)` first prints `p`, a `String`, with no newline
     (*in_prompt*, `in_prompt_int`).
   - With nothing left to read it raises an `Error` with the text `EOF`,
     after it has printed the prompt (*in_eof_catch*, *in_prompt_eof*). So a
     function that calls it must be declared `raises` (`in_noraise`).
   - It does not check the bytes, unlike `read()` (*in_badutf8*). That is
     probably a bug, see below.
   - Several calls in one expression read in the order of the operands
     (*in_two_args*, *in_two_prompts*). `open("/dev/stdin", "r")` goes on
     where `input()` stopped (*in_mix*).
6. **Arguments.** `from std.sys import argv` is needed (`ar_noimport`).
   `argv()` is a `Span` of `StaticString` that cannot be changed (`ar_set`).
   The first is the name of the program as it was called, the rest are the
   arguments as they were given, empty ones too (*ar_some*, *ar_ix*).
   - An index past the end stops the program, as for any `Span`
     (`ar_range`), and a negative literal is `negativeIndex` (`ar_neg`).
   - An element compares with a literal, and gives a `String` by
     `String(…)` (*ar_eq*, *ar_string*).
7. `open` and `input` are names of the prelude, which a program can declare
   again (`rd_name_open`, `rd_name_input`), as #1597's rule says.
8. **Writing**, which 22 of the 797 public programs do. `"w"` empties the
   file or makes it, with its directories, `"a"` adds at its end, and `"rw"`
   keeps what is there and has one position for reading and writing
   (*wr_trunc*, *wr_dirs*, *wr_append*, *wr_rw*, *wr_rw_seek*). What is
   written can be read at once by another handle (*wr_read_while_open*).
   Writing to a handle of `"r"` does nothing and raises nothing
   (*wr_no_rmode*). `print(…, file=f)` prints to it (*wr_print_file*).

## Checked on programs that the rule had not seen

A script that applies the rule wrote random programs that read files whole
and in parts, seek, open files that are missing, read lines of standard
input and use arguments, and predicted their output. It was right on
140 of 140 at the default level and on 40 of 40 at `-O0`.

## What the model would need

1. **A place for the input.** A program's result would be a function of the
   program *and* of its input: the bytes of standard input, a list of
   arguments, and a map from path to bytes. The input can be fixed before
   the run, so the semantics stays deterministic. An empty input is what the
   model has today.
2. **State.** The map, which writing changes, the position in standard
   input, and one position for each open handle. A handle is then a value
   that cannot be copied, whose destructor does nothing to see, and `read`
   is a call that raises. A flat map from path to bytes does all that the
   Advent of Code programs need. Directories, permissions and links are not
   needed, and the model can say that they are not supported.
3. **Library.** `IOError` with its texts (point 4), a check for valid UTF-8,
   `Path` with `/`, `read_text` and `exists`, `input`, `argv`. The text
   methods that nearly every such program calls next, such as `split`, are a
   feature of their own.
4. **The model's executable** needs the input too. Simplest is one file in
   the form below, `--input FILE`, or the real files, which it reads before
   the run.
5. **The probe format** needs one optional field in a probe's `.json`, and in
   each case of a `.cases.json`:

   ```json
   "input": {"stdin": "ab\n", "args": ["7"], "files": {"in.txt": "1\n2\n"}}
   ```

   Bytes that are not UTF-8 need a second form, `{"latin1": "a\u00ffb"}`.
   `scripts/conformance.py record` then runs the program in an empty
   directory of its own that holds these files, with that standard input
   and those arguments. Today it runs a program in the caller's directory
   with the caller's standard input, so a probe that calls `input()` would
   wait for the keyboard. The checks (`check`, `sweep.py check` and the
   weekly run) must do the same.
6. **Left out of any probe:** the text of `argv()[0]`, which depends on where
   the program was built.

`with` can be modelled first, and alone. Programs that only use `with open(…)`
then need points 1 and 2 of the rule here.

## Errors with no class yet

| Error | The compiler's message | Program |
| --- | --- | --- |
| a module that does not exist, as before `std.` was needed | unable to locate module 'sys' | `from sys import argv` |

## Left out: a likely compiler bug

`input()` gives a `String` that is not valid UTF-8 when the line is not, and
a loop over its characters reads past its end. The draft is
`docs/conformance/compiler-bugs/issue-1821-input-utf8.json`, for #177.

## Status

Steps 1 to 3 are done, with 52 probes here and 115 programs in the project's
files. The model agrees with four of the probes: two that declare
`open` or `input` themselves, and two that lack an import. The others are in
this folder's `behind.json`. The model step waits for the decision on input.
