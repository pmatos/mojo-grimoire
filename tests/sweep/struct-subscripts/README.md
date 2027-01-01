# Feature: a struct's subscript as a place

Part of the feature of #1599
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
in a folder of its own so that each list of probes stays small. The rule is
in [members-places](../members-places/README.md), whose points 4 and 5 are
about these programs: what `r[i]`, `r[i].n` and `r[i].t.n` do when `r` is a
struct with `__getitem__`, `__setitem__` or both.

## Probes

`late.template` holds the declarations that `late_1.cases.json` and
`late_2.cases.json` share; `T` and `H` are those of members-places.
`r[i]` is a `T` and `q[i]` an `H`, both late subscripts, with a getter and
a setter.

- `p_late_*`: the whole subscript or a field of it given to each kind of
  use; `p_get_*`, `p_setonly_*`: a subscript with a getter or a setter
  only; `p_int_*`: one that gives an `Int`; `p_ref_*`, `p_refset_*`: a
  getter that returns a reference, without and with a setter.
- `k_late_*`: fields of a late subscript at each depth, and a late
  subscript inside another.
- `w_*`: whether the value or the subscript is read first in a store.
- `q_late_*`: static methods, copies, references and `M`, a type that
  cannot be copied; `e_late_*`: errors.
- `r_late_0` to `r_late_4`: random programs that the rule predicted, eight
  functions each.
- `g_*`, `n_*`, `x_*`: reading a part of what a getter gives, next to other
  operands that print. They share `getters.template`: `q` has a late
  subscript with a `UInt32` index, `g` a getter with a `String` index, `s` a
  getter that changes it, `r` one that returns a reference, and `o`, `w`, `k`
  and `m` give something that has a subscript itself. `g_*` is one form each,
  `n_*` a subscript of a subscript, and `x_*` are random programs.
- `w` and a letter: changing a part of what a getter gives (rule 5), all from
  `writes.template`. `wa_*` and `wb_*` are assignments, `op=` and `mut`
  arguments next to other operands; `wc_*` getters and setters that raise, or
  take two indices or a `String`, conversions, and subscripts inside other
  places; `wd_*` getters that return a reference, converted arguments, and
  subscripts of values; `we_*`, `wf_*`, `wh_*` and `wi_*` unpacking; `wg_*`
  tuple literals that read such parts; `wj_*` a late getter in an index; and
  `wx_*` random programs; `wk_*` stores into a subscript of a subscript.
- `wl_*`: list literals with a part of a late subscript and a whole one. Those
  of `writes_12` are stored in a late subscript. In `literals.template` the end
  of the name says where the literal stands: `_var` an annotated variable,
  `_arr` one without a type, `_arg` and `_own` an argument, `_fld` a field and
  `_nst` another literal.
- `wv_*` and `wt_*`: a getter and a setter that take the index as a `var`
  parameter (`consumed.template`), and the types of index for which that
  matters (`consumed_types.template`).
- `wm_*` and `wo_*`: subscripts with two indices, or with one by keyword.
  `wm_*` (`indices.template`) are the forms above on `m[i, j]`; `wo_*`
  (`indices_order.template`) compare one index with two where a conversion, a
  conditional or a store has an order. `wm_c_*` and `wm_b_*` copy, transfer,
  bind and pass `m[i, j]`, and in `wm_m_*` a setter takes its index `mut`.
- `wr_*`: `ref h = q[i]`, for getters that give a value or a reference
  (`references.template`), and `wq_*`: getters with two indices that return a
  reference (`by_reference.template`).
- `op_two*`: `g[i, j] op= v` where the element has several overloads of the operator, for any
  number of indices; `mut_two*` and `method_two`: such an element as a `mut` argument, and as
  the receiver of a method, of overloads (`several_overloads`, `in_place.template`).
- `tmp_*`: `make()[i, j] op= v`, an element with several indices of a value that is no place.
  The value, the indices and the operand are evaluated and the getter called; a setter that takes
  `self` as `mut` is then `immutablePlace`, and one that only reads it is called. The model
  rejects the element of a struct for `unknownVariable` and accepts that of a number (#2501).
- `wn_*`: `w[i] op= v` (`in_place.template`). The name gives the type of the
  element, `v`, `r` or `i` for a getter that gives a value, a reference, or one
  that may not change, `1` or `0` for a setter or none, and the number of
  indices.
- `tmp_*` and `par_*`: a part of a subscript of a value that a call gives, and of one of
  a `read` parameter, where the struct has a getter that returns a reference and a setter
  (`getters_of_values.template`). The next letter is `c`, `i` or `m` for an element that is
  `Copyable`, `ImplicitlyCopyable` or `Movable`, and the last one says what is done with it.
- `wy_*`: a whole `s[i]` or `s[i, j]` beside other operands
  (`whole.template`).
- `xs_*` and `xo_*`: what an assigned value is converted to, and which getter
  and setter run (`conversions.template`). `xs_*` name the parameters (`one`,
  `two`, `kw` for keywords, `mix` for a `*j` after an index, `pack` for `*i`, `conv`
  for an index that is converted), the types that the getter gives and the setter
  takes (`I` an `Int`, `F` a `Float64`, `A` a struct that an `Int` converts to), and
  the value. `xo_*` with two numbers have several getters or setters, and the
  others read, change and store such a subscript in each kind of statement.
- `ob_*`: getters and setters with parameters in brackets (`open_setters.template`).
- `d_*`: members of the elements of a dictionary, with `Int`, `UInt32` and
  `String` keys (`dictionaries.template`).
- `i198_*`: the examples of #198, folded into the feature.

## Rules for what is stored

1. **Two conversions.** In `s[i] = v`, `v` is converted to the type that the
   getter gives, and then to the type of the setter's last parameter. An
   error in the first is an error of the program, even when the setter would
   take `v` itself.
2. **One evaluation.** The indices are evaluated once, in the order of the
   text, then the value. The getter runs late, at each read, and then the
   setter, both with the same indices.
3. **Overloads.** The indices choose the getter among several, and with the
   converted value the setter. The two need not be declared alike: one may take
   `*i` where the other takes `i, j`.
4. **Augmented.** `s[i] op= v` converts the result of the operator, as an
   assignment converts its value. With a getter that gives a value and no setter, `s[i, j] = v` and
   `s[i, j] op= v` are `immutablePlace`, after any error in the call of the getter and before one in `v` (`na_*`),
   and so are those of `s[i]`. This holds for any `s`: a variable, a field, an element or the result of a call (`nr_*`).
   Of several getters, the one that the index chooses decides: where it gives a reference, `s[i] = v` is stored (`ng_*`).

5. **A setter called by its name**, `s.__setitem__(i, v)`, is a call like any other: it
   has no getter, and `v` converts once, to the setter's type (`wc_*`).
6. **Brackets change nothing.** Rules 1 to 3 hold where the getter, the setter or both have
   parameters in brackets, and for `s.x = v` with `__getattr__` and `__setattr__` (`ob_*`). With
   a getter that gives an `Int` and `__setitem__[T: Writable](mut self, i: Int, v: T)`, `s[0] = "x"` is
   `typeMismatch`, and with one that gives a `Float64`, `s[0] = 1` stores `1.0`. Without a getter any
   store is `missingMethod`, and an index that the getter does not take is the getter's error.
7. **A getter whose `where` is false** is none that fits, `noMatchingMethod`, whether or not the struct has others (`a_*`,
   `d_where*`, `wg_*`). The others are chosen among as if it were not there, by number, name and type (`gc_*`).
8. **Getters with and without brackets** in one struct are chosen among as the overloads of a method are, also in an
   augmented assignment and in a compile-time value (`gc_brackets_*`, `gc_beside_brackets*`).

## Status

The model agrees with all but 34 of the 2,027 probes, which `behind.json` lists. Nine of them are getters (#2501):

- a `where` in a generic function or behind an attribute (`wg_in_generic*`, `wg_attribute`), and one that only what stands
  around the subscript proves, or that nothing proves (`gc_proven_*`, `gc_fails_named_2`, `gc_getter_where_*`);
- a `*i` beside a getter that a trait asks for, where the model stops while the program runs
  (`gc_plain_where_pack_in_trait`).

It reads and changes a part of a late subscript as rules 4 and 5
of members-places say, with one index or several, and stores as the rules above
say. Some wait for `-> ref [self.f]`.
Three are a form of the compiler bug
[D-0034](../../../docs/conformance/compiler-bugs/d0034.json) (#177): `swap(q[1].n, q[1].xs[0])`,
two `mut` parts of what a getter with `-> ref [self]` returns, which may be the
same place, is accepted (`wd_n_m2`, `wd_r_m2`, `wd_r_sw`).
A few are rare forms of rule 5: a pattern that
assigns to an element of a list in a late subscript, a `for` whose target is
a part of one, and a tuple literal inside another.
