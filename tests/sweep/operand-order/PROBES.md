# Operand order: the probes

The probes of the operand-order feature ([README.md](README.md)), by
prefix.

Each program prints what it does, so the order of its lines shows the
order of the steps.

- `a_CTX_X_Y`: two operands, one that changes a counter `k` and one that
  reads it. `CTX` is a free call (`call`), `print`, a `@fieldwise_init`
  construction (`init`) or `+` (`op`). Kinds: `P` reads `k`, `L1` is
  `[k]`, `L2` is `[k, 0]`, `RR` is a call that returns a reference to
  `k`, `C` is a call that changes `k` (`bump(k)`), `G` is a late getter
  that changes `k` (`r[k]`).
- `b_two_X_Y`: two operands over two values, `t1` and `t2`, whose
  destructors print. Kinds: `VC` copies into a `var` parameter, `VM`
  moves into one, `RD` borrows, `FD` reads a field, `LN` is a literal
  of a field, `GT` is a late getter indexed by a field, `CT` is a call
  that reads the value. The order of `del` lines shows when each value's
  last use happened.
- `b_one_X_Y`: the same, with one value in both operands.
- `c_set_I_V` and `c_add_I_V`: `xs[I] = V` and `xs[I] += V`, with an
  index and a value that read or change `k`.
- `d_*`: programs that the reviews of #1538 and #1540 found, on which `main`
  and the compiler differed.
- `e_ref_getters_CTX`: two subscripts of one struct whose getter changes it
  and returns a reference into it, as the operands of a call (`call`), a
  method call (`method`), `print`, a `@fieldwise_init` construction
  (`init`), a literal (`literal`) and a chain of operators (`chain`). The
  rule says that both getters run before either reference is read, as
  #1550 showed for an operator.
- `f_CTX_X_Y`: an index into an `Int`, `n[peek(k)]` (`NC`) or `n[z[k]]`
  (`NG`), beside a call that changes `k` (`C`) or a late getter (`G`), in
  a call, `print`, a construction, `+`, a method call and a literal that
  is the value of a `var`. `peek` and the getter of `z` print and give 0.
  `NR` and `GR` are `n[xs[0]]` and a call that appends to `xs`. `f_two_*`
  and `f_one_*` are the `b_` probes of a late getter, `w[t1.n]`, with an
  index into an `Int`, `n[t1.z]` (`NT`), where the field `z` holds 0.
  `f_mut_*` and `f_ref_*` pass `n[z[k]]` to a `mut` or a `ref`
  parameter, beside a call, a late getter or `k` (`P`). `f_listidx_*`
  index a list with it, `f_neg_*` and `f_and_*` put it under `-` and
  `and`, `f_field_*` and `f_elem_*` index a field and an element of a
  list, and `f_str_*` pass it to `String`, `f_str_two_*` with two
  arguments. `f_call_NZR_GR` is `n[z[xs[0]]]` beside a call that appends
  to `xs`, and `f_mut_NR_GR` passes `n[xs[0]]` `mut` beside it.
  `f_call_NNG_C` and `f_call_NND_C` nest an index into an `Int` in the
  index of another, `n[n[z[k]]]` and `n[m[d.v]]`, where `d` dies once it
  is read. `f_op_LG_G`, `f_op_LG_NG` and `f_op_LNG_G` put a literal of
  one `Int` on the left of `+`. `f_set_SG_NG` is `s[r[k]] = n[z[k]]`.
- `g_mut_X_Y`: `s[z[k]]` (`SG`), a subscript of the struct of the `g_`
  probes, passed `mut` beside a call or a late getter.
- `g_set_I_V` and `g_add_I_V`: the `c_` probes with a struct whose getter
  returns a value, and whose setter prints, as the target. `g_add_str_G`
  and `g_add_V_C` are `s[r[k]] += V` where the element is a `String` or a
  struct with `__iadd__`.
- `h_set_I_V` and `h_add_I_V`: `n[I] = V` and `n[I] += V` into an `Int`.
  The index is a call that changes `k` (`ZC`), a late getter that changes
  `k` (`ZG`), both giving 0, or `xs[0]` (`XS`). The value is a call (`C`),
  a late getter (`G`), `k` (`P`) or a call that appends to `xs` (`GR`).
  `h_set_NZG_C` and `h_add_NZG_C` store into `n[z[k]][0]`.

- `j_*`: probes from the review of the second step-4 PR (#1582).
  `j_radd_N` and `j_radd_S` are `n[k] += v` and `s[k] += v` with a
  value that has only `__radd__`, and `j_strkey_C` a setter with a
  `String` index that runs a call. `j_varkey_*` and `j_key_call` pass a
  `String` key to a getter that takes it `var` or borrows it, and
  `j_vk_*` take such a key in an assignment, a nested index and a
  variable. `j_transfer_twice` is `take(d^, eat(d^))`, which moves `d`
  twice. `j_refget_*` use a getter that returns
  a reference, beside a setter. `j_refval_N` is `n[z[q.a]] = q[0]`, and
  `j_del_N` is `n[t[d.v]] += p(1)`, where `d` dies once its field is
  read.
- `k_*`: probes from the third step-4 PR (#1582). `k_nested_struct*`
  store through `s[J][0]`, where `s` has a getter and a setter and its
  element is an `Int`, with `J` an element of a list, a place a getter
  returns, or a variable. `k_refnoset_assign` assigns through a getter
  that returns a reference and has no setter. `k_mut_self_add` uses a
  `mut self` operator on a setter's element, and `k_mut_imm_base` passes
  `mut` a subscript of an immutable base.
- `n_*`: probes from the review of that PR. `n_key_*` and `n_idx_owner`
  pass `mut` a late getter whose key is a call, a literal or what a
  value owns. `n_temp_*`, `n_drop_*`, `n_getraise` and `n_err_*` raise
  in the getter, the call or the setter, and destroy the temporaries.
  `n_inval_*` hold a reference that the stored-back element invalidates.
  `n_nest_*` pass `mut` or store into a late getter inside another, and
  `n_refnoset_mut` passes `mut` a getter that returns a reference and
  has no setter.
- `o_*`, `p_*`, `q_*`: probes from the later reviews of that PR. `o_wb_*`
  store back after a call whose other arguments read the index last,
  and after a method, a constructor or a function value. `o_raise_*`
  raise there, `o_err_*` misfit beside a setter subscript, and
  `o_refnoset_*`, `o_overload_mut` and `o_method_*` use the subscript as
  a field's base, an overloaded call's argument or a receiver. `p_*` pass
  a `var` copy beside a subscript stored back. `q_*` extend `o_*`.
- `r_*`: a list element `xs[0]` beside a late getter whose getter takes
  `xs` `mut`, `m[xs]` (#1463), as the operands of each kind of
  operation (`init`, `fnval`, `str_two`, `op`, `cmp`, `radd`, `assign`,
  `store`, `lit`), with the element copied (`var`), read by value, or
  borrowed (`str`, `struct`, `ref_param`), before or after the getter,
  passed `mut` or not. `r_trivial_*` use a `TrivialRegisterPassable`
  element, `r_mut_self*` a getter on `mut self`, `r_nochange` a getter
  that takes the list `mut` and leaves it as it is, `r_retref*` a
  reference that a call returns, `r_lit_untyped*` a literal with no type
  as the value of a `var` and `r_listinit_lit*` one passed to
  `List[Int]`, `r_ref_getter*` the late getter passed to a `ref`
  parameter, `r_range_lit_*` a literal as an argument of `range`,
  `r_int_index_getter*` the getter in the index of an `Int`, `k[m[xs]]`,
  `r_ref_lit_*` a literal `[m[ys]]` passed `ref` as the index of
  another late getter, `mr[[m[ys]]]`, before or after an element of `ys`
  and also before the end of a loop body and of an `else` branch,
  `r_read_lit_first` the same literal passed `read`, `r_ref_index_elem*`
  an element passed `ref` as such an index, `r_lit_arg_*` a literal as an
  argument for an `Int`, `r_int_index_mut` and `r_int_index_var`
  `k[m[xs]]` passed `mut` and copied,
  `r_ref_lit_bound*` such an index beside a reference bound before the
  call, `r_ref_lit_mixed*` such a literal that also holds an element of
  `ys`, `r_set_*` such an index in a subscript store `mr[[m[ys]]] = V`,
  passed `read` and written as a call, `r_mi_lit_*` a literal of one
  `Int` passed `ref` to a late getter, `r_ref_lit_two_turns` two such
  indices in one call and `r_two_index_*` a
  subscript with two indices, `r_nested_call_ref` a reference passed to a
  nested call after a late getter, `r_getter_*ref_index_*` a late getter as
  such an index, `r_set_conv_ref_mut*` a store whose setter takes it
  `mut`, `r_self_getter_*` a getter that changes its own struct beside an
  index its setter reads again, `r_raise_built_index*` a built index whose
  getter raises, `r_built_index_last_use*` the last use of a value in a
  built index, `r_ref_getter_index_*` a getter that returns a
  reference as such an index, `r_set_conv_*readonly*` a setter's `mut`
  index that cannot change, `r_lit_untyped_*index*` an untyped literal
  holding a getter with a late index, `r_setter_int_index_back` a
  setter that changes its `Int` index, and `r_move_beside_getter`,
  `r_int_index_beside_mut`, `r_getter_by_name_index`,
  `r_iter_getter_index` other operations beside such a getter, `r_inner_setter*` a getter passed `mut` as the index
  of another getter, `r_set_conv_mut_index_*` a setter's `mut` index that
  is a variable, an element or a reference a getter returns,
  `r_set_conv_lit_var_index` a literal of one `Int` as that index,
  `r_set_conv_nested_back` a late getter as that index,
  `r_set_conv_store_readonly_ref` a store through a read-only reference
  as that index, `r_ref_getter_index_origin_mut` a getter returning a
  reference passed `mut`, and `r_lit_elem_*` a literal of one element of
  a list beside a getter that changes the list.
- `ri_*`: a getter that returns a reference into its index, `ref [i]`, passed `mut`, with an `op=`, and beside other
  operands: with an index that may change and one that may not, two indices, `ref [self, i]`, a list, a value with a
  destructor, a part of the element, several getters, and a generic struct (`ref_index.cases.json`).
- `t_*`: late getters beside literals, moves and references, from three templates. `late.template` (structs whose
  getters take, change or borrow their index): `t_move_*` a move in a getter's index beside a literal,
  `t_pend_*` the same beside calls, `t_in_*` the operator `in` and literals compared, `t_elem_*` elements of a list and
  of an `Int`, `t_ref_*` and `t_first_*` getters passed `ref`, `t_lane_*` an element of an `Int` whose index
  changes a list, passed `mut`. `stores.template`: `t_store_*` the last uses in the indices of `n[s[e.v]][0] = 3`.
  `again.template`: `t_again_*` what dies between the two runs of the getter in the inner index of `n[I][J] = V`.
  `moves.template`: `t_lit_*` a literal that moves a variable and reads it.
  `t_tuple_*`: tuple literals with a late getter, with a type and without, in calls, returns and comparisons.
- `tx_*`: an index that starts at a temporary, `xs[Loud(1)[]] += f(4)`, of a list, an array, an `Int`, a `Dict` and
  a struct with a setter. `tl_*`: an element of a literal that a method returns by reference, `[m.first()]`, beside a
  call that changes `m` (`temp_index.template`).
- `l_CTX_*`: a literal that holds a late getter and a call, or an element
  of a list and a call that appends to it, as an operand (`print`, `call`,
  `op`) or on its own, as the value of a `var` (`var`) or of an assignment
  (`set`).
- `m_CTX_X_Y`: an element of a list, `xs[k]` (`XP`), `xs[r[k]]` (`XG`) or
  `xs[idr(k)]` (`XRR`), beside a call (`C`) or a late getter (`G`).

Every index into an `Int` in these probes is 0 on the compiler too: the
compiler ignores the index, which is a compiler bug, and the model checks
it as an array's of length 1 (D-0009), so another index would test that
ruling, not the order.
