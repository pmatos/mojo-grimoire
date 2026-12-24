# Feature: paths

A part of the feature *logging, random numbers, paths and temporary files*
(#2048) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)); see
[logging](../logger/README.md) for the other parts. Reading and writing
through a `Path`, `exists`, `isfile`, `getsize` and the like are in
[input](../input/README.md). Here are the functions of `std.os.path` and the
methods of `Path` (`std.pathlib`) that only work on the text of a path.

## Rule

This rule explains the recorded result of every probe in this folder. A path
is its text, and nothing here looks at the files.

1. **Arguments.** The functions take a `PathLike`: a `Path`, a `String`, a
   view or a literal, and any struct of the program with `__fspath__`, which is
   called once (`pt_norm_path`, `pt_fspath`, `pt_fspath_own`). A number is
   `typeMismatch` (`pt_norm_int`). They give `String`s of their own.
2. **`splitroot(p)`** gives three texts: an empty drive, the root and the
   rest. The root is all of the `/`s at the start if there are one or two of
   them, and one `/` if there are more (`pv_root`).
3. **`normpath(p)`** keeps the root and works on the names between `/`s. Empty
   names and `.` go away. `..` takes the name before it away; with none it
   stays in a relative path and goes away after a root. An empty result is `.`
   (`pv_norm`).
4. **`split_extension(p)`** cuts the last name at its last dot, unless only
   dots stand before that dot. The two parts together are always `p`
   (`pv_ext`, `pt_split_ext`). It is declared to raise (`pt_split_ext_noraise`),
   as `expanduser` is (`pt_expanduser_noraise`); the others are not
   (`pt_norm_noraise`).
5. **`is_absolute(p)`** is whether `p` starts with `/` (`pv_root`).
   **`join(a, *b)`** takes `String`s only (`pt_join_kinds`).
6. **`expanduser(p)`** replaces a `~` at the start by the variable `HOME`
   without the `/`s at its end, if a `/` or nothing follows. An empty result is
   `/`. `~name` stays as it is when no such user exists (`pv_home`,
   `pt_home`).
7. **`expandvars(p)`** replaces `$name` and `${name}` by the variable of the
   environment, once, from left to right (`pt_expandvars_env`).
   - A name after `$` is the longest run of ASCII letters, digits and `_`
     that does not start with a digit. Between braces it is all up to the `}`,
     or up to the end if there is none (`pv_vars`).
   - A name that is not set, or set to an empty text, stays as it is written, and so do `$` and one of
     `*#$@!?-` or a digit, which are read together, and `${}` (`pv_vars`,
     `pw_b1`, `pw_b2`, `pw_b3`).
8. **`Path`** is a struct with one field `path`, a `String`. A `String` or a
   literal converts to it (`pt_param_default`, `pt_hash`); a number does not
   (`pt_int`).
   - `a / b` and `a.joinpath(b, c)` put one `/` between the texts, unless the
     left one already ends in `/`. So `Path("") / "x"` is `/x`, and
     `Path("a") / "/x"` is `a//x`, unlike in Python (`pv_join`,
     `pt_div_string`). `/=` does the same to a variable, and takes a `String`
     but no `Path` (`pt_itruediv`, `pt_itruediv2`). `joinpath` takes `String`s
     only (`pt_joinpath_path`). A text on the left of `/` is `missingMethod`
     (`pt_rdiv`), as is `+` (`pt_add`).
   - `name()` is the text after the last `/`. `suffix()` is the part of it
     from its last dot on, and empty if that dot is the first or the last
     character. So `..a` has the suffix `.a`, but no extension in 4 (`pv_ext`,
     `pw_a1`, `pw_a7`, `pw_a8`).
   - `parts()` cuts the text at each `/` and gives views of it, empty ones
     included (`pt_len`, `pt_parts_str`). They end with the path
     (`pt_parts_view`).
   - Two paths are compared, ordered and hashed as their texts are, with a
     `String` too (`pt_cmp`, `pt_sort`, `pt_hash`): `a//b` is not `a/b`. An
     empty path is false (`pt_bool`). A path is written as its text, and its
     `repr` is `Path('a')` (`pt_repr`).
   - `Path.home()` and `p.expanduser()` follow 6 (`pt_home_path`), and
     `Path.devnull()` is `/dev/null` (`pt_devnull`).
   - There is no `parent`, `stem`, `with_suffix`, `absolute` or `glob`
     (`pt_methods_no`, `pt_methods_no2`, `pt_with_suffix`, `pt_methods_no3`,
     `pt_glob`).
9. All of this works at compile time, except what reads the environment
   (`pt_comptime`). The names must be imported (`pt_noimp`).

## Predictions

`normpath`, `split_extension`, `splitroot`, `is_absolute`, `join`, `basename`,
`dirname` and `split` give what the functions of Python's `posixpath` give (`splitext`
for `split_extension`) on all 5,461 texts of up to six characters from `/`,
`.`, `a` and `b`. Point 7 was right on all 19,608 texts of up to five
characters from `$`, `{`, `}`, `a`, `b`, `1` and `/`.

## What is left

All of this is in the model but for:

1. `parts()`, a list of views of the path, which is outside the subset.
2. The trait `PathLike` as a name of the program (`pt_fspath`,
   `pt_fspath_own`): in the model the functions take a `Path`, to which a text
   converts.
3. `setenv` and `unsetenv` (`pt_expandvars_env`, `pt_home`, `pt_home_path`),
   which are part of #1906.
4. The class of the error for `Path("a") / 3`, for `joinpath(*l)` and for the
   method `name` used as a field (`pt_div_int`, `pt_joinpath_list`,
   `pt_name_field`).

## Not recorded

| What | Result |
| --- | --- |
| `normpath` or `splitroot` of a path whose first character is not ASCII | the program stops: a likely compiler bug, [issue-2048-path-first-character.json](../../../docs/conformance/compiler-bugs/issue-2048-path-first-character.json) |
| `expandvars` of `${` and one of `*#$@!?-` or a digit | text is lost: a likely compiler bug, [issue-2048-expandvars-brace.json](../../../docs/conformance/compiler-bugs/issue-2048-expandvars-brace.json) |
| `expanduser("~//a")` | `/a`, without the home folder: a likely compiler bug, reported with #177 |
| `HOME` empty or not set, and `~name` of a user that exists | the home folder in the machine's list of users |
| `abspath`, `splitext`, `isabs` | rejected with a message that has no class; there are no such functions |
