# Feature: pattern matching, taking a value apart

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
This folder holds the probes of point 7 of the
[rule](../match/README.md#rule): when a case moves the parts of its subject
into its `var` names, when it copies them, and in which steps. Many also
show the order in which the subject and the names die, point 8.

## Probes

The types are those of [match](../match/README.md#probes): `T` prints its
copies and its death, `V` its moves too, `M` can only be moved, and `X` is
copied only by `.copy()`.

- `w_TYPE_SUBJECT_KIND`: a whole value, whose subject is new (`tmp`), a
  variable at its last use (`last`), one used later (`later`) or `x^`
  (`move`), bound by a name, `var`, `ref` or `_`.
- `u_TYPE_SUBJECT_KINDS`: the two values of a union, each bound by a name
  (`n`), `var` (`v`), `ref` (`r`) or `_`.
- `n_NEST_TYPE_SUBJECT_KIND`: a value in one or two layers of a tuple
  (`tu`), a struct (`st`), an `Optional` (`op`) or a union (`un`), such as
  `n_tuop_*` for an `Optional` in a tuple.
- `v_LAYER_SUBJECT_KINDS` and `vn_*`: how often each part of a `V` moves,
  with a test (`t`, `te`, `tf`) or `_` beside a `var`.
- `cs_*`: what makes a case copy instead: an `if`, a name, `as`, `|`; and
  the same in `if case`, `guard case` and `while case`.
- `uu_*`: a `var` that is not used; `mvb_*`: the variable after `x^`.

## Status

See [match](../match/README.md#status).
