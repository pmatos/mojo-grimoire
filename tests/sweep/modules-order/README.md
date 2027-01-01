# Programs of several files: what is checked, and when

The second part of the feature of [modules](../modules/README.md) (#1817).
The order inside one file is that of the feature of names (#1597): *a
declaration is checked when something first needs it, and otherwise at its
own turn*. An imported file changes the second half: **its declarations have
no turn of their own.** So an error there is reported only when the program
needs the declaration that holds it.

The errors of a probe have names of their own, `n1`, `n2`, so the message
tells which one came first, and `at` gives its file and line.

## Rule

This rule explains the recorded result of every probe in the folder but one (see the status). The
`files_*` are in [tests/parse](../../parse/files.cases.json).

1. **A file is read when a name is first looked up in it.**
   - `import a` alone only finds the file: a program that never uses `a`
     runs whatever `a.mojo` holds (`lazy_syntax`, `lazy_stmt_top`,
     `queue_import_only_not_loaded`, `queue_value_mod_only`). The packages on
     the way to a module are read, `p/__init__.mojo` for `import p.m`
     (`queue_import_pkg_not_loaded*`, `files_r02_lazy_syntax_init`), and
     `from p import m` does not read `m` (`queue_from_pkg_m`).
   - Reading a file reports, in the order of the text: a statement that
     cannot stand at the top level, a name declared twice other than two
     functions, and an unknown module in an `import` (`load_import_*`,
     `dup_bad_vs_*`, `queue_import_nope_dup*`). Then the files of its star
     imports are read in the same way, the last one first
     (`load_star_unneeded*`, `queue_star_nope_two`, `queue_star_load*`).
   - Of any other declaration it reads the name only. The rest, a syntax
     error included, is met when the declaration is needed (`lazy_syntax_body`,
     `f_syntax_other_*`, `docs_bodyless_unused` in modules), except that an
     unknown character and an open string are met at once (`files_r07_f_syntax_str`,
     `files_r07_f_syntax_badchar`), and an open bracket takes in the declarations after
     it, which the file then lacks (`f_syntax_bracket`,
     `f_syntax_other_sig2`).
   - The module and the names of a `from` import are looked up when one of
     the names is needed, so an unused one may be wrong (`lazy_unused_import*`,
     `first_star_missing*`, `rounds_dup_import_two_a`).
2. **What is checked of an imported file** is each declaration that the
   checked code needs, with its body:
   - *a function* that is named, with the bodies of all its overloads
     (`need_overload_*`, `need_fn_value`);
   - *a constant*, its value;
   - *a struct* that is named, even only as a type: its fields, that it has
     what its traits require, and the bodies of its initializers, its
     destructor and the methods that its traits require, inherited ones
     included (`need_struct_*`, `first_struct_*`). Its other methods and
     constants are checked when they are used
     (`need_struct_eq_noconf_unused`, `need_struct_ct_member`,
     `need_struct_static_unused`, `lazy_struct_method*`);
   - *a trait* that is named: all its members (`first_trait_*`).

   To name it in a `from` import of the `main` file is to need it
   (`lazy_named_unused_body`, `need_star_in_fn`); a star import and a `from`
   import of another file need nothing (`need_star_unused_all`,
   `first_reexp_other`). What a needed body needs is needed too, through any
   number of files (`lazy_type_chain*`). In the body of an imported function,
   a local `comptime` or `from` import that is not used is not checked
   (`need_ct_local_unused`, `rounds_missing_in_local`), while in the `main`
   file it is, after the bodies of all functions (`fn_order*` in modules).
   There too a `from` import in a `comptime if` or `for` is not checked before
   its name is used, taken or not, while an unknown module in an `import` or a
   star import is an error (`imported_comptime_*`).
3. **The order of these checks.** The `main` file comes first, whole: its
   reading, then its turns and rounds as in a program of one file. A `from`
   import has its turn at its place in the text, where the signature of a
   function, the traits of a struct or the value of a constant is checked
   (`first_named_sig_vs_*`, `load_*_vs_main`, `first_missing_vs_before`,
   `imported_turn_*`), and no body. Then the imported files, in passes until
   nothing new is needed (`rounds_*`, `turns_*`, `queue_*`). Each pass
   - goes through the files in the order in which they were first read
     (`rounds_load_*`, `queue_fn_passes_back*`), a file read during the pass
     included, and through each file in the order of the text: the bodies of
     the functions needed by then, and the fields of the structs
     (`rounds_same_file_back*`, `turns_three*`, `load_field_vs_body*`);
   - and then, for all files together, goes through the structs, in the order
     in which something first needed what they hold (`turns_struct_mod_order*`,
     `queue_memb_files*`, `load_struct_*_order`): the bodies of the members
     needed by then, in the order of the text (`turns_struct_pending*`,
     `queue_memb_*`).
4. **The errors that need the paths of a body**, a variable without a value
   and a missing return, come after all of these, and only for what the
   functions of the `main` file can reach. Their rule and probes are in
   [modules-flow](../modules-flow/README.md).
5. **Errors of instantiation**, such as a constant index outside an `Array`,
   come last and only for what `main` runs, as in one file (`f_inst*`).

`random_*` are forty-five programs from the generator that
[modules](../modules/README.md#rule) describes, with more errors of the last
kind. `random_syntax_*` are 26 of 900 random programs with syntax errors among
the errors of types, whose first error is one of types. A syntax error has the
place in this order that it has [in one file](../syntax/README.md).

## Status

All 434 probes are recorded. The rule explains all but `later_method_then_function`, where files are read through
another imported file: the compiler checks a method in the first before a function in the second. The model agrees on all in
the class of the error, and there reports the error of the function. What is known of that order is in point 9 of
[property-tests-names](../property-tests-names/README.md), where validity depends on it (#2501).
The state of the feature is in
[modules](../modules/README.md#status).
