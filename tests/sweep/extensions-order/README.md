# Extensions: the order of errors

The fifth part of the feature of [extensions](../extensions/README.md)
(#2503): which error of a program comes first. The order without extensions is
that of [names-order](../names-order/README.md), with its turns and rounds.

## Rule

1. **The head of an extension** is its target, then its traits, then what is
   wrong in its body without looking into a member: a field, brackets after
   the name, a clash with the struct, a constant given twice (`o_target_*`,
   `o_trait_*`, `ow_*_then_*`, `ow_own_dup_*`, `cl_*` in `extensions`). An
   extension above its struct reports the clash too (`o_clash_ext_first`).
2. **The heads of a file are checked together, at the turn of its first
   extension.** In the `main` file that turn, in the text among functions with
   their bodies, heads of structs and constants, checks in this order
   - the extension itself,
   - the other extensions of the same struct, in the order of the text,
   - all other extensions of the file, in the order of the text.

   So an error in the head of the last extension comes before one in a
   function between the two, whatever structs they extend
   (`i_turn_then_*`, `i_other_struct`, `j_err_other_turn_*`, `l_rest_*`,
   `l_struct_between_head_err`), and an extension of the same struct comes
   before an earlier one of another (`j_err_turn_two_later`,
   `l_group_clash_first`, `n_main_*`). Extensions of imported files are not
   checked then (`i_from_fn_first_err_order`).
3. **A lookup of a member of `P`** checks the heads of the extensions of `P`
   that the body sees, and of no other struct. So their errors come at the
   first such use, when it is before the first extension
   (`cl_member_use_finds_ext_error` in `extensions`, `i_lookup_then_*`,
   `j_err_other_lookup*`, `j_err_other_target`).
4. **The members of extensions**, their signatures, values and bodies, are
   checked in the round of the members of structs. So is that a special
   function must be a method (`o_ext_before_struct_error`, `ow_special_*`,
   `l_member_*`, `l_const_later`). What a method says in brackets is part of
   its signature, so an unknown bound in `f[A: Nope]` comes after the errors of
   all functions, also in a struct without an extension (`gw_*`, `gx_*`, `gb_called_ext`),
   and so do the brackets of an initializer that an extension adds (`gy_init_*`). The round goes through structs and
   extensions *in the order of their turns*. All extensions had theirs at the
   first one, in the order of point 2, so they stand there, before a struct
   that is below the first extension (`o4_ext_above_fn_struct_below`,
   `random_turns_196`, `random_turns_303`, `random_turns_318`). A lookup that
   checked a head before does not move the extension
   (`o4_lookup_does_not_move`).
5. **What a trait misses** comes next, at the *struct*, in the order of the
   structs, and then the errors of paths (`o_missing_req_*`, `ow_req_*`,
   `ow_ext_flow_then_fn_flow`, `n_req_vs_fn_body`).
6. **In an imported file** the heads are checked after the whole `main` file,
   in the order of the text, with no struct first (`n_imp_*`,
   `l_imported_order`), and only a lookup brings those of one struct forward
   (`n_imp_lookup_Q`). The members are checked only when they are used
   ([extensions-files](../extensions-files/README.md#rule)).

`random_turns_*` are programs of two structs, functions and three to seven
extensions with errors in all places. A predictor written from points 1 to 5
gives the line of the first error of each, and of the 220 programs that they
were chosen from. The rule "each extension at its own place in the text"
fails on 36 of those, among them the ones named in point 4.

## Status

All probes are recorded and explained. Eight are in `behind.json` (#2501): two of `gy_init_*`,
where the model reports the brackets of an added initializer at the turn of the struct, and six of `eo_*`,
programs with a wrong head in an imported extension that no lookup checks. By
point 6 its error comes before those of the bodies of its file and of the files
after it. The model reports the body's error first. It agrees on all others; see
[extensions](../extensions/README.md#status).
