# Property tests: names and files

The third part of the feature of [property tests](../property-tests/README.md)
(#2508): what must be imported, and which file sees the method `strategy`.

## Rule

1. **Names.** `Rng`, `PropTest`, `PropTestConfig` and `Strategy` are in
   `std.testing.prop` and must be imported. `std.testing` has none of them
   (`im_*`).
2. **The method `strategy` comes from extensions of the library**, so the rule is
   that of the extensions of a program (#2503, its folder `extensions-files`).
   Where a file does not see it, `Int8.strategy` is `unknownAttribute`.
   - The module `std.testing.prop.strategy` declares `Strategy` and has the
     extensions of all four types. Its modules `simd_strategy`, `list_strategy`
     and `string_strategy` have only their own, the last one those of `String`
     and `Codepoint`. `std.testing.prop`, its `random` and its `runner` have
     none (`vi_package*`, `vi_numbers_*`, `vi_lists_*`, `vi_texts_*`).
   - So `from std.testing.prop import Strategy` shows all, with `as` too, and
     `from std.testing.prop import PropTest` shows none (`vi_strategy*`,
     `vi_test*`).
3. **`from M import x`**, when `x` is resolved, gives the file what `M` has
   then and what the module that declares `x` has, whatever `x` is
   (`vi_package_rng`, `vi_numbers_rng*`).
   - In the `main` file, `x` is resolved at the import. The body of a function
     above it does not see the method, unless it stands after a use of `x`, and a
     method of a struct does (`vi_import_below`, `vi_below_*`).
   - **In a file that another one imports, `x` is resolved only when it is
     needed.** So a function there that calls `Int32.strategy()` is
     `unknownAttribute` though its file imports `Strategy`, until something has
     used `Strategy` (`vm_module_draws`, `vm_prop_test_in_module`,
     `vm_module_used_*`). An expression checked before does, in the body
     or in a function that it calls (`vm_body_line_before`,
     `vm_draw_calls_g*`). So does the signature or the trait of *any* name that
     the program imports from that file, called or not (`vm_order_*`,
     `vm_body_after_imported_*`, `vm_draw_signature`, `vm_method_in_module`,
     `vm_module_strategy_type`).
4. **A module of the library gets extensions too, when a file takes `Strategy` from it** (`vp_*`).
   `std.testing.prop`, its `runner`, `simd_strategy`, `list_strategy` and `string_strategy` all import
   `Strategy`. The first file that resolves `Strategy` *through* one of them gives this one all the
   extensions. From then on, a file that resolves any name from it has them.
   - So two files of property tests work when the main one imports `Strategy` from `std.testing.prop`,
     used there or not, and the other resolves `PropTest` or `Rng` before its call
     (`vp_tests_in_two_files`, `vp_tests_type_only`, `vp_rng_line_before`). They do not when nothing
     of the package is needed before the call (`vp_needed_before`, `vp_by_path`), or when the main
     file imports only `Rng` or `PropTest` (`vp_main_takes_*`).
   - It counts by `from M import Strategy`, through other files too (`vp_through_file`), and by the path
     `M.Strategy` (`vp_path_*`). The path gives the file that writes it nothing.
   - Each module counts alone. `Strategy` from `std.testing.prop.strategy` or from `simd_strategy`
     gives the package nothing (`vp_main_from_strategies`, `vp_numbers_strategy`), and that from the package gives
     `runner` nothing (`vp_runner_not_given`). `PropTest` and `PropTestConfig` are declared in `runner`, so
     they give what `runner` has, also when they come from the package (`vp_runner_gives_test`, `vp_random_1`).
   - What the library does itself does not count: a call of `test`, or `_SIMDStrategy`, which is a
     `Strategy` (`vp_library_own_use`, `vi_numbers_only`, `vi_two_names_private`, `vi_second_import_after_use`).
5. **`from M import *`** gives what `M` has at any time, also what it gets later (`vp_star*`,
   `vp_path_file_star`), and for each name what its module has once the name is used. A name that `M` itself
   imports is then resolved for the file with the star: `M` gets nothing
   (`vp_main_star_*`, `vp_file_star_not_passed`, `vp_two_stars*`). So `from std.testing.prop import *` shows
   nothing until the text above has used `Strategy`; calling `test` does not
   (`vi_star_*`, `vi_test_star`, `vi_test_then_strategy`), and
   `from std.testing.prop.strategy import *` shows all at once, also in an
   imported file (`vm_module_package`, `vm_prop_test_in_module_star`).
6. **`import M`, `from P import M`** and `M.x` give the file that writes them nothing
   (`vi_import_package`, `vi_from_package`, `vi_package_name_used`,
   `vm_module_star_use`).
7. **A file passes on what it has.** A file that imports any name from another
   gets what that one has by then: by a star, or by a signature or a
   trait that names `Strategy` (`vm_through_package_star`,
   `vm_star_of_package_star`, `vm_own_struct_imported`, `vm_main_gets_from_*`,
   `vm_comptime_value`, `vm_reexported`, `vm_two_files_on`, `vm_package`). It
   gets nothing if that file has not needed `Strategy` (`vm_through_module`).
8. **An import inside a function** is for that function alone, and counts once
   the name is used, or at once with a star of a module that has the
   extensions. A use later in the same expression is too late (`vi_inside_*`,
   `vi_import_in_method`). What it gives to a module (point 4) is for all. In the main file a name that
   nothing uses is resolved after every body of that file and before those of the others, so
   it is in time for these wherever it stands (`vp_inside_*`, `vi_inside_unused*`). In another file it never is
   (`vp_unused_in_other_file`).
9. **Every body of the main file is checked**, used or not, and also with a type
   that is still open, `Scalar[dtype]` (`vi_unused_*`). One of an imported file
   only when it is used (`vm_unused_module_error`), and after the main file: the files in the order in which
   they are first read, and each from its top, not in the order of the calls (`vp_used_*`).

   Methods come after functions, by point 3 of [modules-order](../modules-order/README.md), with one addition (`vo_*`).
   That point says that a file read during a pass is part of it. That is so for what `main` imports itself.
   A file that is first read through another one comes after the methods of the files before it, and then its
   own functions and the methods needed by then follow, before the next such file. So with a suite of tests in
   each of two files, called from a third, a method in the first gives `std.testing.prop` its extensions
   before a function in the second needs them (`vo_suites_*`, `vo_method_gives`, `vo_imports_swapped`). Structs take their
   turns in the order in which something first needs them, whatever their files (`vo_random_3`, `vo_random_6`).
   This is not the whole rule: see the status below.

10. **An extension of the program** (`__extension P:`) has a list of its own, by the rule of
   [extensions-files](../extensions-files/README.md). Its methods see the library's extensions as any body of
   the file does, a program may give its own struct a `strategy` in one (`vx_*`).
11. **None of this changes the rest of a program.** The words `testing` and
   `strategy` may stand in a comment, in a text or as names of the program (`of_words_*`), and a
   program with property tests keeps its decorators, its targets and the names of its
   functions (`of_*`). It may start with a docstring (`of_docstring*`). What the library
   calls its own parameters and declarations is free: a program may have a
   `struct T[n: Int]` or a function `Rng_` beside its property tests (`of_generic_*`, `of_where_*`,
   `of_declares_*`).

A real program meets points 3 and 4 at once. A file of property tests that another file imports needs
`from std.testing.prop.strategy import *`, or a main file that imports `Strategy` from `std.testing.prop`.

## How the rule was tested

Points 4, 5 and 8 explain 137 programs written by hand. They predicted 147 of 150 random programs of two or three
files, which mix these imports, paths, stars and uses. The other three, `vp_random_1` to
`vp_random_3`, corrected what `PropTest` gives. The model then agreed on all of these and on 150 fresh ones.

Those had no methods. The order of methods in point 9 agrees with 40 random programs of four or five files that have some, two of which
corrected it, and with 77 of 80 fresh ones.

## Status

The model agrees on all probes of this folder but three, which [behind.json](behind.json) lists under #2501. The other
three of those 80 programs, they show that the order in point 9 is not exact when files are read through others:

- `vo_method_of_same_file`: a method needs another struct of its file and a function of a new file. The compiler
  checks the method of that struct first, the model the function.
- `vo_struct_before_method`: a body needs a function of one new file and a struct of a second. The compiler
  checks the method of this struct before that of a struct that the function needs, the model after it.
- `vo_second_struct_first`: `main` imports two structs and calls the second one first. The compiler checks
  its method first, the model that of the struct named first in the import.

To let the methods go on until none is needed, in the order of their uses, explains these three but not
`vo_suites_gives_function_uses_method`.
