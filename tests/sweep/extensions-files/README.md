# Extensions: which file sees one

The fourth part of the feature of [extensions](../extensions/README.md)
(#2503). Its programs have several files. The order in which files are read
and checked is that of [modules-order](../modules-order/README.md).

## Rule

1. **Each file has a list of extensions**, and a body finds the members of
   those in the list of its own file, whoever calls it (`m_a_uses_b`,
   `m_main_ext_unseen_in_a`, `z_in_c_main_sees`). The list holds:
   - the extensions that stand in the file, wherever in its text;
   - those that stand in a file that it imports with a star, and in the star
     imports of that file, and so on, even when no name of them is used
     (`m_other_star`, `v_star_star*`, `w_star_after_main`), with **what the
     `from` imports of those files have added by then** (`x2_star_use_adds`,
     `random_files_5137`, `random_files_5199`). This part is read anew at each
     lookup;
   - for each name of a `from` import, **when the name is resolved**, all that
     is then in the list of the file it comes from, whatever the name is and
     whether it is renamed (`m_other_from_other`, `v_as`, `v_prelude_name`),
     and so of each file on the way to its declaration (`m_trans_c_other`,
     `v_two_hops`, `v_middle_has_ext`).

   A `from` import copies: what the other file adds to its own later does not
   arrive (`z_from_and_mod_call_first`, `x2_from_target_not_live`). `from p
   import m` copies the list of the package `p`, not that of its module `m`
   (`v2_pkg_sub_import_*`).

   The target of an extension is a use of the struct's name too. When a lookup
   first checks the head of an extension of a star import, its file adds what
   comes with the struct's name, and the next lookup finds it
   (`x2_star_live_target`, `x3_target_second_lookup`, `x3_target_earlier_fn`).
2. **When a name of a `from` import is resolved.**
   - In the `main` file, at the turn of the import, or at a use of the name
     that is checked before. So the body of a function above the import does
     not see the extensions, unless it used the name before
     (`w_import_after_main*`, `w_import_after_fn`), and neither do a constant
     and the fields of a struct above it (`v2_const_above_import*`,
     `v2_struct_field_param_above`). The members of structs and extensions,
     signatures and values included, come later and do (`w_method_after`,
     `v2_struct_method_default_above`, `v2_ext_body_above_import`,
     `v2_ext_const_main_below`), unless something above needed them
     (`v2_ext_const_above_import`).
   - In an imported file, only when something first needs the name. So the
     extensions are seen after that use, in the order in which the expressions
     are checked, and not at all when the name is unused (`z_in_c_used_before`,
     `z_in_c_used_after`, `z_in_c_used_same_line*`, `z_in_c_unused`,
     `v_from_dot`). The signature of a function, the traits of a struct and
     the value of a constant that `main` imports are checked at the turn of
     the import, so the names in them are resolved then (`z_sig_param`,
     `z_struct_trait`, `z_const_uses`, `or_trait_file_method_unseen` in
     `extensions-conform`), and the fields and bodies are not
     (`z_struct_field`, `z_body_call_first`).
   - A name that a star import passes on is resolved when it is used
     (`v_star_used*`, `z_star_c_sig*`).
   - In a function, `from b import n` adds to the list of that function only,
     when `n` is used, and a star at once (`w_local_*`, `v_local_*`,
     `m_other_import_local*`).
3. **`import b` adds nothing**, and neither does `b.n` (`m_other_import_mod*`,
   `m_same_file_mod`, `w_file_module_*`, `v_submodule_from_pkg`). A value of
   the type does not carry them (`m_other_through_mod*`), but a name imported
   from the struct's file does (`m_same_file_value`).
4. **The struct is found by its declaration and its own name.**
   - An extension belongs to the struct that its target resolves to, not to
     another of the same name (`m_shadow_*`, `v_same_name_*`).
   - It is found only when the target is spelled as the struct is declared.
     With `from a import P as Q`, `__extension Q:` is checked, and its members
     and its conformance are never found (`m_main_extends_as*`, `v_ext_as_*`,
     `w_b_as`, `w_as_*`).
5. **Clashes** are those of [extensions](../extensions/README.md), among the
   extensions in the list. Two files may give one struct the same method, each
   for its own bodies (`m_two_same_each_own`), and a body that sees both is
   ambiguous (`m_two_same_used`). Of two constants the first of this order is
   found: the imports of the function (`s_local_*`), the extensions of the
   file, the star imports with *the last one first*, each with its own star
   imports after it (`s_star*`, `v2_two_stars_const`), and what `from` imports
   added, here or in a file of a star import, in the order in which their names
   were resolved (`v_clash_same_const_two_files*`, `s_from_bcd`, `s_from_dcb`,
   `s_used_order_from`, `x2_order_*`, `x3_two_stars_*`).
   Between a constant and a method of one name the first of this order decides
   too, not the text (`cs_*`). If it is the constant, a read gives its value
   and a call is `missingMethod`. If it is the method, a read is an overloaded
   name. Each file reads its own (`hc_*`).
6. **What the language calls is looked up in the body's list too** (`sy_*`,
   and `lb_*` for the types of the library). Where a body does not see the
   extension, the use is the error that it is without one: `noMatchingInit` for
   an initializer, `typeMismatch` for an implicit conversion, `notAList` for a
   subscript, `missingMethod` for a call, an in-place operator and `with`,
   `unknownAttribute` for a method. The struct's own member is used where one of
   an extension is not seen. An expression at file scope, a nested function and
   a closure see what their file or the function around them sees (`fn_*`,
   `ni_*`).
   - An initializer that the body does not see changes nothing there, whatever
     its parameters are: `*a`, `**k`, ones with default values or ones that
     take only a name (`ui_*`, `aa_kwonly*`). Nor does it make a move or a copy
     ambiguous (`um_*`, `x_move_*`, `u_copy_*`), which it does where it is
     seen (`rv_*`). So it is with one that has `*a` beside others (`pk_*`).
   - *A subscript needs a getter that the body sees.* With a setter alone it is
     `missingMethod` (`ss_setter_alone*`), and an assignment asks for the getter
     first (`ss_*`, `sg_*`, and `getter_first` in
     [struct-subscripts](../struct-subscripts/README.md)). One seen getter that
     does not take the index has its own error, such as `typeMismatch`, and
     several have `noMatchingMethod` (`sl_get_*`).
   - *A constant made with an initializer of an extension* is made with the one
     that its own file sees, wherever it stands: at file scope, in a function,
     as a default value, as a length or in brackets (`ci_*`, `sk_*`, `pc_*`).
7. **What is checked of an imported extension.** Its head, a field in its body
   and what its traits miss, once it is in the list of a file that is checked,
   and after the bodies of the `main` file unless a lookup needs it before
   (`v_err_target_*`, `m_err_missing_req_*`, `tests/parse/extension_files.cases.json`,
   `v_err_clash_imported*`, `zc_unread_orphan*`). The members, as methods of an
   imported struct, only when they are used (`m_err_unused_ext`,
   `m_err_sig_imported_unused`, `v_err_special_imported*`,
   `v_err_dup_imported`). Nothing of a file that is only named in `import b`
   (`v_err_target_mod_only`, `v_err_req_mod_only`).

`zc_*` combine this with the third point of
[extensions-conform](../extensions-conform/README.md#rule).

`random_seen_*` are programs of two files that each give one struct initializers,
methods, subscripts and constants of the same names, with uses in any order.
They are chosen from 1,110: those on which the model was wrong, and 36 others.

`random_files_*` are programs of up to six files with extensions, imports and
uses in any order. A predictor written from points 1 to 3 gives the first
error of each, and of 277 of 278 that ran. The last one is reduced to
`y4_shrunk`.

## Status

All probes are recorded. The rule explains all but five: `y4_shrunk`,
`y4_main_P_from_e`, `y4_c_P_from_a`, `y4_c_uses_fd` and `y4_d_uses_fb`. In
these, two files import each other with a star, one of them has an extension,
and the file whose extension is looked for gets the struct's name through the
other. Then that other file does not see what the first one's `from` import has
added. With any part of that taken away the rule holds (`y4_*`), and so it does
in the other cycles of star imports (`y2_*`, `y3_*`).

The human ruled on 2026-12-30 that this is the bug of
`docs/conformance/compiler-bugs/issue-2503-import-order.json`: such an extension
is seen from the start. The model accepts the five programs, as the fixed
compiler would, so they wait in `behind.json` for that bug (#177). So do nine that use a member
without naming it, such as a subscript, before the `from` import that brings the
extension (`sy_above_import`, `sy_in_c_before`, `fn_nested_from_import` and six of
`ni_*`): the compiler rejects them, and the model already sees the extension there.
So do `rv_local_import` and `rv_method_local`, where a function imports the file
with the extension in its body, and a move stands before the first use of that import.

These wait for other rules (#2501):

- `ol_const_plain`: a constant in a struct of one line.
- `sl_get_*`, `sl_call_*`, `ss_str_*`, `random_seen_4052` and `random_seen_5091`:
  the one getter or `__call__` that the body sees does not take the arguments,
  and another file has one too. The model rejects the program with
  `noMatchingMethod`, as it does for several.
- `ci_init_default` and `sk_init_brackets`: a default value of an initializer
  that is made with an initializer of the same struct is `recursiveStruct`, also
  without an extension (`pp_init_default_*` in `defaults`).
- `pc_f_overload_*` and `random_seen_1016`: a method with a default in brackets
  beside one with arguments, also without an extension
  (`pl_brackets_beside_default` in `defaults`).
- `random_seen_2083`: the order of errors of `eo_*` in
  [extensions-order](../extensions-order/README.md#status).
- `ui_keywords` and `ui_none_name`: `**k` without `var`, or a parameter with the
  name `_`, is an error only in an initializer that is looked at, and the model
  finds it when it reads the file.

See also
[extensions](../extensions/README.md#status).
