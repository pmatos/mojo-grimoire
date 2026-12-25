# Feature: the number of lanes as a value

A part of the feature *SIMD vectors* (#1813) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what a
running program can do with a `SIMDLength`, and which number of lanes `join`
and `split` give when that of the vector is a parameter. How a number of lanes
is computed and inferred in brackets is in [simd](../simd/README.md) (point 16).

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was "a `SIMDLength` is an `Int` with another name, which each use
turns into one". The probes refuted the first half: it is a type of its own
with fewer operators, and an `Int` next to one becomes a `SIMDLength` as
easily as the other way round.

1. **Where one comes from.** A parameter `W: SIMDLength`, the member `length` of
   a vector and of a number, a constant of that type, and `SIMDLength(k)` of an
   integer (`sw_*`, `sx_ct*`, `sv_ctor*`). An `Int` or an integer literal becomes one
   where one is expected; a `UInt`, a `Bool` or a float does not (`sv_ann*`,
   `sx_def`, `sv_calls*`, `sy_ret`). `SIMDLength()`, one of a text and one of a
   `Bool` are `noMatchingInit`, one of a float `violatedConstraint`.
2. **What it becomes.** Where a number of any type or a vector is expected, it
   is converted, and fills all lanes (`sy_u8`, `sy_f64`, `sy_v`, `sy_fu8`,
   `sy_app`, `sy_lst`, `sy_arr`). It does not become a `Bool` or an
   `Optional[Int]` (`sy_b`, `sy_optn`), though `Bool(n)` is fine (`sv_boolc`).
   It indexes, counts in `range` and repeats a text as an `Int` does
   (`sv_idx*`, `sv_range*`, `sy_mulstr`, `sy_setidx`), but is no bound of a slice of a
   list (`sy_slc`).
3. **Operators.** Two of them have `+ - * // / ** & >>`, which give a
   `SIMDLength`, the six comparisons and the unary `-` (`op_two`, `op_signs`).
   They round as those of an `Int`, and `/` as its `/` does.
   - An `Int` or a literal on the right becomes a `SIMDLength`. For `% << | ^`,
     which two of them lack (`missingMethod`: `sl_n*`), the one on the left
     becomes an `Int` instead (`op_lit`, `op_int`).
   - On the right of an `Int`, a literal or another number it takes that type, and
     so it does on the left of a number that is no `Int`; a float literal
     makes it a `Float64` (`op_litl`, `op_intl`, `sv_mix*`, `sy_add*`, `sy_cmp*`,
     `sy_vec*`).
   - Of the augmented operators it has `*=` and `>>=` (`op_aug`); the
     others are `missingMethod` (`sl_a*`). A number or a vector on the left
     takes it with each of its own (`op_augint`).
   - It has no unary `+` or `~`, no `is` and no truth (`missingMethod`: `sv_pos`,
     `sv_inv`, `sv_not`, `sv_and`, `sy_is`).
4. **Two that convert to each other.** `[W, k]`, `[k, W]` and `W if c else k` of
   an `Int` $`k`$ that is no literal are ambiguous, `typeMismatch` (`sv_listk*`,
   `sv_ternk*`). A literal beside it becomes a `SIMDLength`, but the first
   element of a list decides: `[3, W]` is a list of `Int` (`sv_listl2`,
   `sy_l3w`, `sv_ternl`, `sy_tern7`). `min` and `max` give the type of the first
   argument (`sv_max*`, `sv_minn`, `sy_minu`).
5. **Traits.** It is `Copyable`, `Comparable`, `Indexer` and
   `TrivialRegisterPassable`, and not `Writable`, `Hashable`, `Boolable`,
   `Intable` or `Defaultable` (`sy_conf`, `sx_gen*`). So it has no text: `print` and
   `format` are `notPrintable`, `String`, `repr` and a t-string `noMatchingInit`
   (`sw_p`, `sv_str`, `sv_repr`, `sv_tstr`, `sv_fmt*`). It has no member that a
   program can name but these operators (`sx_meth`, `sx_max`, `sx_dir`).
   `abs` and `divmod` are `typeMismatch`, `round` and `pow` `noMatchingInit`.
6. **A parameter as a place.** `W` is a constant: `ref r = W` is
   `escapingReference`, and a variable of its type is no argument in brackets,
   `valueAsType` (`sv_ref`, `sv_typ`).
7. **Twice the lanes.** `join` and `interleave` of vectors of `W` lanes have
   `2 * W` lanes, for a `W` of either type. All that is equal to it as a
   polynomial is the same type: `W * 2`, `W + W`, `W << 1` (`jo_split_*`,
   `jo_join2_*`, `jo_joinw_*`, `jo_joinsh_*`, `jo_inter_*`, `jo_ann_*`).
8. **Half the lanes.** `split` gives two vectors of `W // 2` lanes only when
   `W` is a `SIMDLength`; for `W: Int` the type in the program is that of another
   division, and nothing can name the result (`jo_split_*`,
   `jo_annh_*`, `jo_swap_*`). What `deinterleave` gives is never `W // 2`
   (`jo_deintret_*`). Halves of the same vector fit each other (`jo_deint_*`).
   - No step undoes another: `join` of two halves and a half of a `join` do not have
     `W` lanes (`jo_splitjoin_*`, `jo_joinsplit*`).
   - `split` of one lane is `violatedConstraint` where the function is
     instantiated (`jo_one_*`). A recursion that ends there under
     `comptime if` is fine, and infers the half only for a `SIMDLength`
     (`jo_rec_*`, `jo_recx_*`).
9. **In the type of a parameter.** `W // 2` is computed for a known
   `SIMDLength`, so `f[4]` takes 2 lanes, but not for an `Int`, whose type
   stays `4 // 2` and fits nothing; `W ** 2` and `8 // W` are never computed
   (`mf_*`, `mg_*`).

## In the model

`SIMDLength` is a struct written in Mojo that the program gets when it names the type or
the member `length` (`MojoGrimoire.Parse.lengthSource`). Inference converts it
(`MojoGrimoire.Parse.lengthAs?`), and `MojoGrimoire.Comptime.resizedName` gives
`join` and `split` their number of lanes. The model agrees with all but these
probes, listed in [behind.json](behind.json): `SIMDLength(k)` of an integer
that is no `Int` (`sv_ctoru`), `length` of a number that no variable holds
(`sw_s`), a `SIMDLength` as the bound of a slice (`sy_slc`), and the function
`index` (`sx_genidx`, `sy_idxc`), which the model lacks for every type.

## Predictions

The operators on a `SIMDLength`, `op_*`, were predicted from point 3 for the four
kinds of operand, and all were right. `mg_*` came from the question why
`f[4]` fitted `jo_swap_l` and not `jo_swap_i`, and gave point 9.
