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
     (`m_other_star`, `v_star_star*`, `w_star_after_main`);
   - for each name of a `from` import, **when the name is resolved**, all that
     is then in the list of the file it comes from, whatever the name is and
     whether it is renamed (`m_other_from_other`, `v_as`, `v_prelude_name`),
     and so of each file on the way to its declaration (`m_trans_c_other`,
     `v_two_hops`, `v_middle_has_ext`).

   The list is not cleared or made again: what the other file adds to its own
   later does not arrive (`z_from_and_mod_call_first`).
2. **When a name of a `from` import is resolved.**
   - In the `main` file, at the turn of the import, or at a use of the name
     that is checked before. So the body of a function above the import does
     not see the extensions, unless it used the name before
     (`w_import_after_main*`, `w_import_after_fn`), and a method does, since
     methods come later (`w_method_after`).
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
   ambiguous (`m_two_same_used`). A constant comes from the file imported
   first (`v_clash_same_const_two_files*`).
6. **What is checked of an imported extension.** Its head, a field in its body
   and what its traits miss, once it is in the list of a file that is checked,
   and after the bodies of the `main` file unless a lookup needs it before
   (`v_err_target_*`, `m_err_missing_req_*`, `m_err_field_imported`,
   `v_err_clash_imported*`, `zc_unread_orphan*`). The members, as methods of an
   imported struct, only when they are used (`m_err_unused_ext`,
   `m_err_sig_imported_unused`, `v_err_special_imported*`,
   `v_err_dup_imported`). Nothing of a file that is only named in `import b`
   (`v_err_target_mod_only`, `v_err_req_mod_only`).

`zc_*` combine this with the third point of
[extensions-conform](../extensions-conform/README.md#rule).

## Status

All probes are recorded and explained; see
[extensions](../extensions/README.md#status).
