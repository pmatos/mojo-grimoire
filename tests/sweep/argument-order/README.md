# Feature: the order in which arguments are made

A part of the feature of conditional expressions (#1753)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)), beside
[implicit](../implicit/README.md), whose rule 5 it completes, and
[operand-order](../operand-order/README.md) (#1582). It covers what a call does
between the last of the calls in its arguments and its own body: which argument
is copied, moved, converted or built first, and how often each value moves on
its way. The structs of the probes print each copy, move and conversion.

## Rule

The first hypothesis was that the conversions of a call wait for all the
arguments, and that everything else happens where it stands. The probes kept
the first half. The second is wrong: a copy, a list and a tuple wait too.

1. **Two rounds.** First everything that the arguments call is called, in the
   order of the text, inside literals too. Then, parameter by parameter, each
   argument is made in its turn: a place is copied or moved into a `var`
   parameter (`vt_*`, `cv_*`), a value is converted, one that becomes an
   `Optional` included (`ovo_*`, `oov_*`), and a list literal is built (`vl_*`,
   `va_*`). So `f(a, [b, mk()])` calls `mk`, copies `a`, copies `b` and builds
   the list.
2. **A tuple of places** takes its turn in the second round
   (`two_pp`, `vt_pp`, `tvt_*`). Its elements are places that may change, lists
   and such tuples. Any other tuple is built in the first round, as soon as its
   elements are there: one with a call, a constant, a sum or a transfer in it
   (`two_pc`, `two_px`, `vi_*`, `vs_*`), and one with a borrowed value that
   cannot change, such as a `read` parameter, an element of one, a `ref`
   parameter or the variable of a loop that borrows (`pr_read`, `pr_list`,
   `pr_ref`, `pr_for`). A `mut` or `var` parameter and a `ref` to a variable are
   places that may change (`pr_mut`, `pr_var`, `pr_bind`).
3. **A list literal that is an argument** calls what its elements call in the
   first round, and converts them one by one when its turn comes (`vlc_*`,
   `lcv_*`, `lisv_*`, `lisa_*`). A tuple in it follows rule 2 (`llt_*`).
4. **A literal elsewhere** loads its elements by the same rules (`nest_*`,
   `lit_*`, `as_t`, `ap_t`). Where its type is expected, by a variable with a
   type, a `return` or an assignment, each element is converted as soon as it
   is evaluated (`lc_e`, `lo_e`), and a list in it is built before the
   other elements are loaded (`ty_nl`, `ra_3`, `ra_5`, `ra_8`).
5. **How often a value moves.**
   - A variable at its last use moves once into a `var` parameter and once into
     a conversion (`vcv_*`, `ovo_p`, `ct_o`), but twice into a tuple, a list or
     an array: once as it is loaded and once into the literal (`two_pp`,
     `ct_t`). A transfer `x^`, a call's result and a copy move once
     (`two_px`, `two_pc`).
   - A tuple, an `Optional` and an array hold their values themselves, so
     moving one moves each value in it (`mo_*`, `mr_*`, `ms_*`, `mv_t`). A
     `List` moves as a whole (`ml_*`).
6. **Deaths** follow [implicit](../implicit/README.md), rule 7: the last made
   dies first. `print` is such a call: what its arguments make lives until the
   line is written, and dies with the variables that are last read there, `var` parameters
   before all others (`pt_*`). What a call inside an argument takes dies with that
   call (`pt_4`, `pt_6`).

7. **What a list literal moves** (`ao_lit_*`) is gone once the literal is built, in the second round. So another
   argument that the call itself reads is `uninitializedUse` when the literal moves it, whichever of the two
   comes first: a variable or a field, passed by any convention but for one that rule 1 copies before
   (`ao_lit_ft`), a number too (`ao_lit_li`, `ao_lit_il`), the receiver of a method (`ao_lit_fr`), what a
   function returns a reference to (`ao_lit_idt`, `ao_lit_g2`), and what a `ref` is bound to (`ao_lit_ref`). What the first round has read is safe: a value that a call,
   an operator or `copy()` made of it (`ao_lit_num`, `ao_lit_op`, `ao_lit_lo2`). Two literals are built one after the
   other, so `f([b], [b^])` is accepted and `f([b^], [b])` is not (`ao_lit_ol_c*`). One literal that moves a
   place twice is `argumentExclusivity` (`ao_lit_dup`, `ao_lit_nst4`), and one may read a place that it moves
   (`ao_lit_own*`). The operands of `==` count as arguments (`ao_lit_eq`), and so do the elements of a tuple
   (`ao_lit_tup*`).

## Probes

All names but those of `printed` start with `ao_`. A name that ends in `_d` uses its variables for the
last time in the call, and one in `_k` uses them again.

- `arguments`: one to three arguments that are places, tuples, lists,
  conversions and optional values; `p` is a place, `c` a call, `x` a transfer.
- `forms`: tuples with constants and texts in them, fields and elements as
  arguments, keyword arguments, literals in an assignment and in an unpacking.
- `held`: moves of optional values, arrays, lists and structs that hold them,
  and literals whose type is expected.
- `lists`: list literals as arguments, with conversions in them.
- `returns`: tuples in a `return`, and lists inside tuples.
- `printed`: `print` and functions like it, with temporaries, variables and parameters.
- `borrowed`: arguments that are parameters of each kind, `self`, references
  and loop variables.
- `moved`: a list literal that moves a variable, beside another use of it in the same call.

## Status

The model agrees on every probe but `ao_lit_optl`, where a number that the literal moves away becomes an
`Optional` ([behind.json](behind.json), #2501).
