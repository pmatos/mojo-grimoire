# Parts of late subscripts

Points 4 and 5 of the rule for members, receivers and subscripts as places
([README.md](README.md)): what a program does when it reads or changes a part
of `r[i]`, where `r` declares both `__getitem__` and `__setitem__`.

4. **Reading a part of a late subscript.** `r[i]`, where `r` declares both
   `__getitem__` and `__setitem__`, is a late getter, and so is any field
   of it, `r[i].n` or `r[i].t.n`: as an operand it waits for step 2, when
   the getter is called, and its value is held in a temporary, whose part
   is then used as in rule 1 (`k_late_n_*`, `k_late_two`, `q_late_*`). A
   method on it is a nested call, which runs in step 1 (`k_late_get*`). A
   part of it cannot be transferred: `transferFromElement`
   (`k_late_field_T`). The type of the index makes no difference. In detail
   (`g_*`, `n_*`, `x_*` in struct-subscripts):
   - Step 2 takes the operands from left to right. At its turn, a part of a
     late subscript calls the getter, a whole one gives its value, a place
     given to a `var` parameter is copied and a literal is made
     (`g_copy_before`, `g_n_whole`, `g_lit_copy`). The parts are read once
     step 2 is over, so a getter that changes a field changes what an earlier
     operand reads there (`g_mutself*`).
   - An operation inside another has steps of its own: `k` is called first in
     `r[i].t.add(k())`, and all of it before the operands on its right
     (`g_recv`, `g_nested`).
   - A list literal reads its places and calls the getters of its elements in
     their order, and then reads the parts (`g_lit*`). Each temporary dies when
     its part is read, before the next part is (`wl_o_*`). When a type is
     expected of the literal, by an annotation, an assignment, a `return` or a
     literal around it, a whole late subscript in it is a value instead, made
     in step 1 (`wl_*_var`, `wl_*_fld`, `wl_*_nst`, `lt_*`); as an argument, or in
     `var v = [...]`, it waits for its turn (`wl_*_arg`, `wl_*_arr`).
   - An index is an operand too. In `r[i].xs[k()]` the call of `k` comes before
     the getter, which is called to find the element, in step 1 and so before
     the operands on its right (`g_elem_*`). When `r[i]` is itself a struct
     with a late subscript, so is `r[i][j]`, and both getters wait
     (`n_*`).
   - A subscript with a getter only is a call, which runs in step 1
     (`g_g_*`, `n_23`).
   - A subscript with several indices, or with keywords, is a place by the same
     rule and that of point 5: `m[i, j].n` is read and changed as `m[i].n` is
     (`wm_*`). The indices are evaluated in the order of the text (`wm_r_kn`)
     and converted once all are (`wo_r2`, `wo_v2`).
5. **Changing a part of a late subscript** goes through a copy of the
   whole. With `P` a late subscript and `f` one of its fields, or a late
   subscript of it (`k_late_nested_*`):
   - `P.f = v` is `tmp = P`, `tmp.f = v`, `P = tmp`: one getter, one
     setter. When `P` is itself a part, `r[i].t.f = v`, this is done at
     each level from the inside out, so the getter is called twice and `t`
     is copied, `implicitCopy` if it cannot be (`k_late_deep_store`,
     `q_late_M_deep_store`), while `r[i].t = v` copies nothing
     (`q_late_M_store_t`).
   - `P.f op= v` reads `P.f` with the getter, reads `v`, and then stores
     the result as `P.f = …` does (`p_late_field_aug`, `k_late_deep_aug`).
     A late getter in `v` is called before (`k_late_aug_late`), and its
     temporary lives until `v` is read (`wb_aug2*`).
   - `P.f` passed `mut`, or the receiver of a `mut self` method, is copied
     into a temporary, which the call changes, and is then stored as
     `P.f = tmp` does (`p_late_field_mu`, `k_late_deep_mu`,
     `k_late_deep_bump`). The whole `P` is not copied: the call changes
     what the getter gave (`p_late_bump`, `p_late_mu`). Such a call first
     evaluates and converts the operands that it does not change, and calls
     their late getters. It then copies the parts that it changes from left
     to right, and after the call stores them from right to left, all in its
     turn as a nested call (`wb_mix*`, `wb_m_m2*`, `wb_swp`, `wd_z_*`).
   - The calls inside the index run once, in step 1, before the value. The
     index is loaded and read again for each call of the getter and of the
     setter, so a late getter in it runs each time, and a value it reads
     lives until the last setter (`r_late_*`, `wj_*`). The last index of
     `P[j] = v` is for the setter only, and is read once (`wv_b`, `wv_i`).
     `s[i] op= v` calls the operator on the reference that the getter returns,
     and no setter, if that reference may change (`wn_ir12`). If it may not
     change, the element is copied first, which needs a type that is implicitly
     copyable (`wn_li11`). `ref h = s[i]` names what the getter returns, and
     nothing is stored back (`wr_set`).
     A setter that takes its index `mut` takes no value made for the index, not
     even one that is made once and kept, as in `s[f()] += 1` (`wm_m_m2`).
     The indices of a store are evaluated before a conditional value, as in
     `s[f()] = a if c else b` (`wo_c1`, `wo_c2`).
     When the getter takes its index as a `var` parameter, a value made for the
     index is gone after the first call, `uninitializedUse` (`wv_d`, `wt_t`),
     while a place is copied for each call and an `Int` stays (`wt_*`).
   - An unpacking assignment evaluates the indices first, then all the
     values, and then stores each part as above (`we_*`). In its literal a
     whole late subscript, or an element of a list in one, is a value, which
     moves, and `P.f` is a place, which is copied (`wf_*`, `wi_*`). A place
     in an index is read when the part is stored (`wf_z3`, `wf_z4`). An
     element of a list in a late subscript cannot be assigned to in a
     pattern, `immutablePlace` (`wc_d_un5`), though it can alone, which
     changes the temporary only.
   - In `P.f = v`, a `v` that is a call, an operation, a literal or a whole
     late subscript, or one that is converted, is evaluated before `P` is
     read (`w_t_late_whole`, `w_tn_late_int`, `wc_c_c`, `wb_st_xs2`);
     a place, or a part of a late subscript, is loaded or read after
     (`w_t_late_t`, `w_n_place`, `w_tn_late_n`). In `P[j] = v` the setter
     takes `v`, so a late getter in it is called before `P` is read
     (`wk_*`).
   - The old value of the part dies when the copy of the whole is made,
     before `v` is loaded.
   - The setter needs an `r` that can change, else `immutablePlace`
     (`r_late_field_store`, `e_late_read_only`).
   - A subscript with a getter only gives a value, so none of this is
     allowed on it (`p_get_*`, `immutablePlace`). One whose getter returns
     a mutable reference gives a place, changed directly and never through
     the setter (`p_ref_*`, `p_refset_*`). With a setter too, that getter is
     late: `v` is evaluated before it (`wd_r_*`). When that reference may not
     change, because `r` itself may not, `P.f = v` is a change of a copy again: it needs
     a type that is implicitly copyable, else `implicitCopy`, and then the setter needs an
     `r` that can change, else `immutablePlace`. That holds for a value that a call gives, as in
     `mk()[i].n = 3` (`wd_v_*`, `tmp_*`), and for a `read` parameter (`par_*`). A
     setter with no getter is
     `missingMethod`, reading and storing alike (`p_setonly_*`), and a
     struct with neither `notAList` (`p_noget*`).
