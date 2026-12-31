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
   - A library module gets nothing new when one of its names is used:
     `_SIMDStrategy` is a `Strategy`, and still shows only the method of `SIMD`
     (`vi_numbers_only`, `vi_two_names_private`, `vi_second_import_after_use`).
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
4. **`from M import *`** gives what `M` has at once, and for each name what its
   module has once the name is used. So `from std.testing.prop import *` shows
   nothing until the text above has used `Strategy`; calling `test` does not
   (`vi_star_*`, `vi_test_star`, `vi_test_then_strategy`), and
   `from std.testing.prop.strategy import *` shows all at once, also in an
   imported file (`vm_module_package`, `vm_prop_test_in_module_star`).
5. **`import M`, `from P import M`** and `M.x` give nothing
   (`vi_import_package`, `vi_from_package`, `vi_package_name_used`,
   `vm_module_star_use`).
6. **A file passes on what it has.** A file that imports any name from another
   gets what that one has by then: by a star, or by a signature or a
   trait that names `Strategy` (`vm_through_package_star`,
   `vm_star_of_package_star`, `vm_own_struct_imported`, `vm_main_gets_from_*`,
   `vm_comptime_value`, `vm_reexported`, `vm_two_files_on`, `vm_package`). It
   gets nothing if that file has not needed `Strategy` (`vm_through_module`).
7. **An import inside a function** is for that function alone, and counts once
   the name is used, or at once with a star of a module that has the
   extensions. A use later in the same expression is too late (`vi_inside_*`,
   `vi_import_in_method`).
8. **Every body of the main file is checked**, used or not, and also with a type
   that is still open, `Scalar[dtype]` (`vi_unused_*`). One of an imported file
   only when it is used (`vm_unused_module_error`).

9. **None of this changes the rest of a program.** The words `testing` and
   `strategy` may stand in a comment, in a text or as names of the program (`of_words_*`), and a
   program with property tests keeps its decorators, its targets and the names of its
   functions (`of_*`). It may start with a docstring (`of_docstring*`). What the library
   calls its own parameters and declarations is free: a program may have a
   `struct T[n: Int]` or a function `Rng_` beside its property tests (`of_generic_*`, `of_where_*`,
   `of_declares_*`).

A real program meets point 3 at once: a file of property tests that another
file imports needs `from std.testing.prop.strategy import *`.
