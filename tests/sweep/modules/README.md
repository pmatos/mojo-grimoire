# Feature: programs of several files

A feature of the rule loop (#1817)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). It
says which file an import refers to, which names a file gets from another,
and what happens when files import each other. This folder holds the points
1 to 10 below. [modules-order](../modules-order/README.md) holds when the
declarations of an imported file are checked, which decides whether an error
in one is reported at all, and which file's error comes first, and
[modules-flow](../modules-flow/README.md) continues it with the errors that
need the paths of a body. What a name refers to inside one file belongs to
the feature of names (#1597).

A probe is a row of a `*.cases.json` with its `files`. The compiler is given
`main.mojo`, or the file that `entry` names, and `at` is the file and line of
its first error. A `files_*` is one of the programs with a syntax error, which
are in [tests/parse](../../parse/files.cases.json). To read or run one by itself:

```
scripts/conformance_cases.py tests/sweep/modules/forms.cases.json star
scripts/conformance_cases.py tests/sweep/modules/forms.cases.json star DIRECTORY
```

## Rule

This rule explains the recorded result of every probe in the folder (steps 1
to 3 of the loop). The hypothesis was Python's rule. Most of it held; points
2, 5 and 6 are where Mojo differs.

1. **A program is a file and what it imports.** The program's *root* is the
   nearest directory at or above that of its `main` that has no
   `__init__.mojo`. A file `a.mojo` there is the module `a`, and a
   directory `p` there is the package `p`, with the file `p/m.mojo` as its
   module `p.m`, to any depth.
   - An absolute name such as `p.m` is looked for from the root, whichever
     file imports it. The directory of the importing file does not count
     (`rel_bare_sibling`, `find_pkg_up_abs`, `find_nested_abs_q`,
     `pkgdir_main_up`), so a program whose `main.mojo` is inside the package
     `p` names its neighbour `p.a`, not `a` (`abs_main_pkg`,
     `bare_main_pkg`).
   - For one name, a directory with an `__init__.mojo` comes first, then
     the file, then a directory without one (`both`, `find_init_shadow_file`,
     `find_sub_dir_file`, `find_noinit_shadow_file`). The first one found is
     the only one: `import a.b` fails when `a.mojo` exists beside `a/b.mojo`
     (`mod_file_vs_dir`).
   - A directory without an `__init__.mojo` can be passed through, and
     imported, but declares no names (`pkg_noinit`, `noinit_import_p`,
     `noinit_from_p`, `noinit_from_p_star`).
   - `std` is the library, whatever the program's files are called
     (`mod_std_f`, `find_local_std_pkg`), and its modules are not found
     without it: `import math` is an error unless there is a `math.mojo`
     (`mod_math*`).
   - A dotted path follows files, never names: `from a.b import g` fails
     when `a.mojo` only imports `b` (`find_mod_through_mod*`,
     `find_pkg_through_init`, `find_struct_import`).
   - A file is one module however it is reached, so its types are the same
     types (`find_same_two_ways`), the program's own `main` file included
     (`cyc_main*`).
2. **Relative names.** In a file of a package, `.m` is the module `m` of the
   same package and each further dot goes one package up (`rel_sibling`,
   `rel_parent`, `from_dots3`). In an `__init__.mojo`, `.` is that package
   (`init_uses_sub_name`). A file that is in no package cannot use them
   (`rel_main`, `load_dots_in_plain_mod*` in modules-order), **nor can the program's
   `main` file, even inside a package** (`rel_main_pkg`). Nor can the dots
   leave the outermost package (`rel_too_far`). They need `from`
   (`files_r13_imp_rel`).
3. **What each form binds**, in the file, or in the function that holds it.

   | Form | Binds |
   | --- | --- |
   | `import a` | `a` |
   | `import p.m` | `p`, through which `p.m` can be reached too |
   | `import p.m as x` | `x`, the module `p.m`, and nothing else |
   | `from D import n, k as j` | `n` and `j`, and not `D` |
   | `from D import *` | each name of `D` that has no leading `_` |

   (`imp*`, `from*`, `star*`, `imp_deep*`.) The names of a `from` may be in
   parentheses, with a trailing comma, and only then (`from_paren`,
   `files_r10_from_trail`, `files_r10_star_paren`, `files_r12_imp_paren`,
   `files_r10_from_empty`). An unknown module is an error at its import (`missing_mod`, `missing_sub`), and so is a name
   that a module lacks (`missing_name`).
4. **A submodule is not a member of its package.** `p.m` works only after an
   `import p.m`, in the same scope, or when `p/__init__.mojo` itself has a
   name `m`, such as from `from . import m` (`pkg_only`, `imp_one_sub_other`,
   `init_import_sub_vis`, `init_from_sub_vis_mod`). Another file's
   `import p.m` does not count (`leak_sub`, `find_imp_dot_two_files`). Two of
   them in one scope add up, but one in a function hides the file's `p` whole
   (`imp_two_subs`, `imp_p_and_sub`, `find_imp_dot_fn_and_file`). After
   `import p.m`, `p.m` is the submodule even when the package declares an `m`
   of its own (`init_name_vs_sub_imp*`).
5. **The names of a file** are those it declares, those it imports by name,
   those of its star imports and then the prelude's. All of them can be
   reached from outside, as `a.n` or with `from a import n`: an import is
   passed on (`trans_*`, `from_mod_reexp`, `mod_dotmod_reexp`), a name with a
   leading `_` too (`from_under`, `mod_under`, `find_from_under_reexp`).
   - `from p import n` takes the name `n` of `p/__init__.mojo` if there is
     one, a name of the prelude included, and otherwise the submodule `n`
     (`init_name_vs_sub`, `find_init_*_vs_sub`, `dup_pkg_prelude_sub` in
     modules-order).
   - **Every file starts with an unseen `from std.prelude import *`.** So
     `a.Int`, `a.print(3)` and `from a import Int` work for any `a`
     (`imp_prelude_mod`, `mod_prelude_print`, `from_prelude`,
     `pkg_prelude`).
6. **Star imports** are looked at only when the file has no such name of its
   own, declared or imported, and **the last one written wins**
   (`loc_def_star`, `star_vs_from*`, `two_star*`). They are never ambiguous,
   and never add up to overloads (`two_star_overl`).
   - They pass on what the other file's star imports give it, the unseen one
     of point 5 included. So `from b import *` followed by
     `from a import *` loses a `print` that `b` declares, even when `a.mojo`
     is empty (`prelude_after`, `prelude_struct`); in the other order it is
     kept (`prelude_before`). A module of the library has no unseen import
     (`prelude_std_after`).
   - A name with a leading `_` does not pass, whether the file declares or
     imports it (`star_under`, `under_*`, `find_attr_star_under`).
7. **One name twice in a scope.**
   - Two `from` imports are fine when both give the same declaration
     (`two_from_same`, `from_twice_same`, `use_struct_named_as_dup`).
     Otherwise the name is ambiguous, reported at the second one, used or not
     and even for two overloads or two equal constants (`two_from*`,
     `use_from_ct_*`, `use_from_as_clash`).
   - A module that `from p import m` finds inside the package `p`, whose file
     has no `m`, is an exception when it comes second. It takes the name from
     an imported function, type or constant, and from a module that a file
     imported, and leaves it to another module so found and to a struct of
     the file; nothing is an error (`taken_*`). A later import of the name is
     compared with the first one again (`taken_three_fn`).
   - `import a` may be repeated, and `import p.m` beside it; with an `as` it
     may not, even for the same module (`mod_twice`, `use_import_*`).
   - Every other pair is a redefinition, reported at the second: an import
     and a declaration, or an `import` and a `from`, even for the same module
     (`loc_def*`, `mod_import_as_def`, `mod_name_eq_from`,
     `find_imp_p_from_p2`). A struct followed by a `from` import of its name
     is ambiguous instead (`dupfrom_main_struct` in modules-order).
8. **Files may import each other**, the `main` file included. Functions,
   types and constants of one use those of the other (`cyc_fn`, `cyc_mod`,
   `cyc_star*`, `cyc_struct_list`, `cyc_ct_ok`, `use_big_cycle`,
   `cyc_main*`). What cannot be is a name that needs itself:
   - an import that leads back to itself (`cyc_name*`), and a constant or a
     struct's layout that does, as in one file (`cyc_ct`, `cyc_struct`). An
     import that nothing uses is not followed (`cyc_name_unused`).
   - A file that is in no package cannot import itself (`self_imp*`,
     `self_star`, `self_fn`). A module of a package can, by any path
     (`self_pkg_dot`, `docs_pkg_self_name`, `self_pkg_init_abs`).
   - In a package's own `__init__.mojo`, `from . import m` looks past the
     name `m` that it is about to declare, and so finds the submodule
     (`init_import_sub_vis`, `own_self_as*`, `own_as_*`). The same holds when
     a star import of the package leads back to it (`own_star*`), but not when
     a named import does (`own_from*`).
9. **A declaration belongs to its file.** Its body, types, defaults and
   constants use the names of that file, not those of the caller
   (`mod_struct_int`, `default_x`, `use_default_*`, `fn_same_name`). Two
   structs or traits of one name in two files are two types (`type_same_name*`,
   `use_trait_same_name`). The members of a value need no import, while
   naming its type does (`type_unnamed*`). Printing a struct shows its bare
   name (`prog_name_print`). Everything else, such as when values die, what
   raises and which calls fit, is as in one file (`use_*`).
10. **An import in a function** counts from its place to the end of the
    function, like a `var` (`local_*`, `fn_*`). It hides the file's names, a
    local star import too (`local_shadow`, `find_local_star_vs_file`), and
    clashes with a variable or parameter of its name (`find_local_from_dup`,
    `fn_param_same`). It may stand in the body of a function, a nested one
    included, or of a `comptime if` or `for`, whose names end with it
    (`docs_ct_*`, `docs_nested_def`), and nowhere else inside a declaration
    (`struct_import`, `docs_trait_body`, `docs_while`, `docs_try`).

`random_*` are forty-five programs of two to eight files from a generator of
packages, imports, functions, structs, constants and errors, written after the
rule. A small predictor of these points and those of modules-order gives the
recorded result of each: what it prints, or the file, line and kind of its
first error. After its last correction it was right on 520 more in a row,
which are not recorded.

## What Lojok uses

[Lojok](https://github.com/pmatos/lojok), which the model is to run, has one
package beside its `main.mojo`, with an empty `__init__.mojo`. All its imports
of its own files are of one form, `from lojok.m import a, b as c`, with and
without parentheses, at the top level and with no cycle. `docs_lojok` has that
shape. It needs the points 1, 3, 5 and 9, and of modules-order the points 1
and 2.
Its imported files also call `alloc`, with and without an import of it from
`std.memory` (`mem_*`).

A struct of an imported file keeps the docstrings of its fields and constants,
those that the program uses and the others (`ds_*`), and the constants that
its traits require (`ds_trait`). Public programs do both, and the model did
neither.

## Errors with no class yet

The model gives a module as a value the class `missingMethod`, the class of
any other value without the member that is asked for, and all the others one
class of their own, `invalidImport`. That name is a proposal, not a ruling:
the recordings have no class for these errors yet.

| Error | The compiler's message | Probe |
| --- | --- | --- |
| an unknown module | unable to locate module 'a' | `missing_mod` |
| a name that a module lacks, imported | module 'a' does not contain 'g' | `missing_name` |
| the same for a package | package 'p' does not contain 'f' | `pkg_no_reexp` |
| a name that a module lacks, used | module 'a' has no declaration 'g' | `missing_attr` |
| the same for a package | package 'p' has no declaration 'm' | `pkg_only` |
| two things imported under one name | import of 'f' is ambiguous | `two_from` |
| a file that imports itself | module 'a' cannot import itself | `self_imp_mod` |
| a relative import outside a package | cannot import relative to a top-level package | `rel_main` |
| too many dots | attempted relative import with no known parent package | `rel_too_far` |
| an import in a struct, a loop or an `if` | 'import' statements must be at module or function scope | `struct_import` |
| a module as a value | cannot use package name 'a' as a runtime value | `mod_var` |

## Left out

- The compiler's `-I DIRECTORY`: absolute names are then looked for in the
  root, in each such directory in the order given, and in the library.
  Without it, the directory that the compiler runs in does not count. Tried by
  hand; a probe has no place for options.
- Precompiled packages, and extensions of a struct in another file.
- Files with the extension `.🔥`, which the compiler no longer reads.

No probe showed a likely compiler bug.

## Status

Steps 1 to 4 of the loop are done: all 1,066 probes of the three folders, 509
of them here, are recorded, at both of the suite's compiler settings, and the
rule explains each result but that of `later_method_then_function` of modules-order. The model joins the declarations that a program
needs, from all its files, into one program
(`lean/MojoGrimoire/Parse/JoinedFiles.lean`) and agrees on 1,054 probes, those with
compile-time code (#1814) such as `docs_lojok` included. The
`behind.json` here lists the other 12 (#2501). One needs something the model lacks in one file
too: a name between backticks with a sign in it (`mod_tick`). Ten are programs that the model has
right as one file and not as several, since it gives each declaration a name of its own then
(`mf_*`): an argument of a decorator, `@align(size_of[Int]())` or
`@inline(Level)`, and a call among the targets of a `var`, `var (g(n), g(m)) = …`,
keep the old name; `get_function_name` gives the new one; `__add__` at file
scope is accepted; and the result type of `external_call["fopen", Optional[FILE]]` is not
found. One is an import that nothing uses, in a nested function that nothing calls: the model reads on to the
file with a syntax error that it leads to, and reports that (`inside_unused_broken_far`).
Another 41 programs of several files with a syntax error, which has no class, are in
[tests/parse](../../parse/files.cases.json), with the line and the file of the
error ([design](../../../docs/decisions/conformance-parse-files.md)).
  In `mod_print` a module that is printed is `notPrintable`.

An imported function whose parameter has a bound without `Deinitable` ends no
value where the import looks at its signature (`be_*`, `random_uses_*` in
[extensions-uses](../extensions-uses/README.md)).

One difference has no probe. The model takes a call `x.m()` to reach the
method `m` of every struct that has values in what is reached, not only that
of the type of `x`. So it may report a variable without a value in a method of
an imported struct that the compiler does not look at.

On 17,500 random programs of up to six files, from the generator that found
the rule, the model differs from the rule's predictor on 10. In each, two
imported declarations have an error, and the model reports the other one first.
