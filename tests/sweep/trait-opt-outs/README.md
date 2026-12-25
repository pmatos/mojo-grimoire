# Feature: opting out of a trait

A feature of the rule loop (#2051)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`not K` in the list of traits of a struct, and `@explicit_destroy`. What a
struct that is not `Deinitable` asks of a program is in
[explicit-destruction](../explicit-destruction/README.md).

## Rule

This rule explains the recorded result of every probe in this folder.

1. **Opting out.** Every struct is `Movable` and `Deinitable` unless its
   list says `not Movable` or `not Deinitable`. `not K else "message"`
   gives the text that the error ends with (`d_else`). `not K` is allowed
   for any trait, and for one that no struct has by itself it changes
   nothing (`t_not_register`, `d_not_copyable`, `d_not_writable`,
   `d_not_own_trait`). `not K & L`
   and `not (K & L)` opt out of both (`t_not_two_move`, `t_not_paren_two`).
   These are `traitConformance`: a trait both listed and opted out of
   (`d_both`), also one that a listed trait needs (`d_implied_trait`,
   `t_iterator_deinit`); one opted out of twice (`d_twice`); `not` in the
   list of a trait (`d_not_trait_decl`), twice in an entry (`t_not_not`), or
   with `where` (`explicit-destruction/p_not_where`); and a message that is no string or has no
   `not` (`d_else_int`, `t_else_no_not`). `(Movable & not Deinitable)` is
   an expression, not an entry (`d_amp`: `missingMethod`). The traits that
   a trait needs are: `Copyable`: `Movable`; `ImplicitlyCopyable`:
   `Copyable`; `Comparable`: `Equatable`; `Iterator`: `Movable` and
   `Deinitable`; `KeyElement`: `Movable`, `Hashable` and `Equatable`,
   but not `Copyable` (`t_keyelement_copyable`) (`t_not_icopy_copy`, `t_order_equatable`, `t_iterator_movable`,
   `t_key_hash`, `t_key_deinit`).

2. **`@explicit_destroy("message")`** is the older way to give the message
   and needs `not Deinitable` with none of its own (`d_deco`). Without an
   argument, with another than one string, on a struct that is `Deinitable`
   or beside a message in the list it is `invalidDecorator` (`t_deco_bare`,
   `t_deco_int`, `t_deco_two_args`, `d_deco_plain`, `d_deco_both`). It may
   stand on a trait, and twice (`d_deco_trait`, `t_deco_twice`). On a
   function it is an unknown name (`d_deco_fn`).

3. **What a struct may still do.** It may be copyable, hashable or anything
   else (`d_copyable`, `d_hashable`), have several methods that end it
   (`d_two_ways`), or none, and then no value of it can end
   (`d_no_way_unused`, `d_no_way`). It may declare `__deinit__`, which is
   called by its name only (`d_own_deinit`, `d_own_deinit_lost`,
   `t_own_deinit_not`).

4. **Order of errors.** For a struct, the errors of
   `@explicit_destroy` come first, then an entry of the list that is
   malformed, a name that is unknown, and traits that clash
   (`t_deco_and_unknown`, `t_msg_then_unknown`,
   `t_not_and_unknown_later`, `t_again_then_unknown`). A field that is not
   `Deinitable` is reported with the types of the fields
   (`t_field_then_field_unknown`, `t_field_and_dup_field`,
   `t_field_and_method_error`), and "cannot synthesize move constructor",
   `traitConformance`, after the bodies of the methods
   (`t_field_notmovable`, `t_field_notmovable_order_body`).

## Status

`behind.json` lists the probes on which the model is behind.
