# Feature: links, the working directory and temporary files

A part of the feature *logging, random numbers, paths and temporary files*
(#2048) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)); see
[logging](../logger/README.md) for the other parts. It adds to the file
functions of [input](../input/README.md).

## Rule

This rule explains the recorded result of every probe in this folder. A
program starts in an empty directory, or in one with the files of its input.
An error of the system has the text `OPERATION PATH: REASON (os error N)`.

1. **`stat(p)`, `lstat(p)`**, also as methods of `Path`, give a record of the
   file. `lstat` does not follow a link (`fs_modes`). `st_size` is the number of
   bytes, `st_nlink` the number of names (`fs_stat`, `fs_link`), and `st_mode`
   holds the kind, which `S_ISREG`, `S_ISDIR`, `S_ISLNK` and their like in
   `std.stat` read (`fs_modes`, `fs_stat_dir`). A missing file is
   `stat no: No such file or directory (os error 2)` (`fs_stat_missing`).
   A directory has the rights that `mkdir(p, mode)` gave it, without the right of
   others to write; `makedirs` gives them to the last directory only
   (`fv_dir_modes`). The size of a link is that of its path (`fv_link_stat`).
2. **Links.** `symlink(target, p)` makes a link at `p`; the target need not
   exist and is read from the directory of the link (`fs_symlink`,
   `fu_file_links`). `link(a, p)` gives a file a second name (`fs_link`).
   - `exists`, `isfile`, `isdir`, `getsize`, `open` follow a link; `islink`,
     `lexists`, `remove`, `unlink` do not. Writing through a link that leads
     nowhere makes its target (`fs_symlink`). A link to a directory is not a
     directory for `rmdir` (`fs_symlink_dir`).
   - The errors name the new path: `symlink l: File exists (os error 17)`
     (`fs_symlink_exists`, `fs_link_err`). Links that lead to each other do
     not exist, and opening one gives `os error 40` (`fs_symlink_loop`). Forty
     links on one path are allowed (`fv_loop_40`).
   - `..` after a link goes up from where the link leads (`fv_link_parts`).
   - A `/` after the last name asks for a directory. So a link followed by one is
     followed (`fv_link_stat`), `rmdir` and `unlink` give `os error 20` for it
     (`fv_slash`), and a new link or name with one is `os error 2`, or 17 if
     something has the name (`fw_new_slash`). A link that ends in `/` cannot make a
     file (`fw_open_slash`).
   - A directory cannot be made where a link leads nowhere: 17 at the link itself,
     and 2 below it (`fv_dangling`, `fw_link_parent`). What was made before an
     error stays (`fw_partial`).
   - A file is there as long as it has a name (`fv_names`).
3. **`realpath(p)`** gives the absolute path with no link, `.` or `..` in it.
   Every part must exist, or it raises
   `realpath failed to resolve: No such file or directory` (`fs_realpath`), or
   the reason of another error (`fv_realpath_err`).
4. **The working directory.** `cwd()` (`std.pathlib`) and `Path()` are its
   absolute path. `chdir(p)` changes it, and every later relative path is read
   from there (`fs_cwd`, `fu_chdir_open`); the errors are in `fs_chdir_err`.
5. **`abort()`, `abort(message)`** (`std.os`) end the program at once. The type
   is `Never`, so nothing need follow it (`fs_abort_value`). The message is one
   `String` or t-string: an `Error`, a number or two values are
   `noMatchingInit` (`fs_abort_error2`, `fs_abort_int`, `fs_abort_many`).
   - With a message there is a parameter `prefix`, given by name (`fa_prefix`,
     `fa_prefix_pos`, `fa_prefix_empty`).
   - Since the type is `Never`, a variable that only the other branch sets has a
     value afterwards (`fa_var`), and the call is no value of another type
     (`fa_value`, `fa_in_expr`).
   - At compile time an `abort` that is reached is `failedEvaluation`
     (`fa_comptime_bad`), as are a failed `debug_assert`, a `breakpoint` and a
     critical message of the logger (`fa_const_break`, `fa_const_critical`).
6. **Names of temporary files** (`std.tempfile`). A name is a prefix, `tmp` by
   default, eight characters and a suffix. Each character is number
   `random_ui64(0, 36)` of `abcdefghijklmnopqrstuvwxyz0123456789_`, drawn from
   the shared generator of [random](../random/README.md), so `seed` fixes the
   names and the names use up numbers (`tf_mkdtemp_seq`,
   `tf_mkdtemp_unseeded`).
   - `mkdtemp(suffix="", prefix="tmp", dir=None)` makes a directory with such
     a name in `dir` and gives `dir/name` (`tf_mkdtemp_lit`, `tf_kw`). If it
     cannot, it raises `Failed to create temporary file` (`tf_mkdtemp_nodir`).
     It tries 10000 names before that, whatever the error, and each uses up
     numbers (`tv_fail_draws`, `tv_taken`).
   - Without `dir` it is in `gettempdir()`, the first of the directories that
     `TMPDIR`, `TEMP` and `TMP` name, or else `/tmp` (`tv_tmp`). Each call of
     it, by a function of the module too, uses up eight numbers
     (`tv_tempdir_draws`).
7. **`NamedTemporaryFile(mode="w", name=None, suffix="", prefix="tmp",
   dir=None, delete=True)`** opens such a file. It has `name`, `write`, `read`,
   `seek` and `close` of a file handle (`tf_named`, `tf_named_bytes`), but
   `print(file=f)` does not take it (`tv_print`). Reading needs the mode `rw`
   (`tf_named_noread`). A missing directory is made, as by `open`
   (`tv_named_parent`). The name is `dir`, a `/` always, and the rest, where
   `mkdtemp` adds none after another (`fw_named_slash`, `tv_place`).
   - The file is removed when the value dies, at `close()` and at the end of a
     `with`, an error included, unless `delete` is `False` (`tf_named_drop`,
     `tf_named_close`, `tg_named_raise`, `tf_named_keep`). This holds for a
     file that was there before, too (`tf_named_name`).
   - `exists(f.name)` sees the file, though `f` is not used again: a function on
     paths takes a `String` as it is, so what holds it lives until the call
     ends (`fv_text_lives`, `fw_text_random`).
   - `close` takes the value, so it cannot stand in the `with`
     (`tf_named_closed_in_with`).
8. **`TemporaryDirectory(suffix="", prefix="tmp", dir=None,
   ignore_cleanup_errors=False)`** makes a directory at once, and
   `with TemporaryDirectory() as d` gives its name. At the end of the `with` it
   is removed with all that is in it, links themselves and not their targets
   (`tf_tempdir_local`, `tf_rmtree_links`).
   - Only the `with` removes it: a variable leaves it there (`tf_tempdir_var`,
     `tf_tempdir_var2`).
   - If it is gone by then, removing raises the error of `opendir`
     (`tg_gone2`, `fw_gone`), and an error of the block goes first (`tg_gone3`,
     `tg_gone4`).
   - The checker takes the `with` as one that may stop an error, so a
     `return` or `raise` in it does not end the function (`tg_return`,
     `tg_raise2`).
9. `isatty(n)` is whether the output is a terminal, which it is not here
   (`fs_isatty`). Below 0 it asks nobody,
   so it is `False` when compiling too (`c-calls/tt_isatty_high_half` for one whose low 32 bits are 0), where any other `n` is
   `failedEvaluation` (`c-calls/tt_isatty_*`). `SEEK_SET`, `SEEK_CUR` and `SEEK_END` are 0, 1 and 2
   (`fs_seek_consts`).

## Not recorded

| What | Result |
| --- | --- |
| `abort` that is reached | `ABORT: FILE:LINE:COLUMN: message` with the full path of the file, or no text without a message; a `prefix` parameter replaces `ABORT:`. Then an illegal instruction and a dump of the stack (#172). `try` does not catch it |
| an error raised in a `with TemporaryDirectory()` | dropped, and the program goes on after the `with`, if the directory could be removed. This is fixed in Mojo after the pin (`modular/modular#8028`): the error leaves the `with` |
| `ignore_cleanup_errors=True` when the directory is gone | raises all the same: a likely compiler bug, reported with #177 |
| `gettempdir()` | `TMPDIR` if files can be made there, else `/tmp`; to find out it makes a file, which draws eight numbers |
| `std.subprocess.run(command)` | runs the command in a shell and gives its output without the white space at its end; outside the model |

## What is left

The model follows the rule, and agrees with every probe. Where the machine decides, it chooses: the program starts in the directory
`/program`, `/tmp` is empty, and no file is a terminal.

- The report of an `abort` that is reached depends on the machine, so there the run
  ends outside the subset.
- The user, `getuid()`, and the owner of each file are 0, and the times of each file
  are one fixed time (`fs_getuid`, `fs_stat_times`). The fields of `stat` for the disk
  are outside the subset, and are a `?` in the text of a whole result
  (`fs_stat_print`), whose `repr` is outside the subset.
These are outside the subset:

- After `from std.os import *`, a name of the module that the model lacks is outside
  the subset even where the run does not reach it.
- With no probe: the size of a directory and how many names it has,
  a second name for a link, removing the working directory, and what lies in
  other directories of the machine.
