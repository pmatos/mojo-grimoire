# Operand order: status

The probes on which the model is behind the compiler, for the rule in
[README.md](README.md).

The model agrees on 587 of the 644 probes. It is behind on 57, which step 4
of the loop is to model:

- `f_str_two_NG_C`: an index into an `Int` as an argument of `String`
  with two arguments. The model reads it in step 1, before the call
  beside it changes `k`.
- `r_listinit_lit*`: `List[Int]([xs[0], m[xs]])`, a literal with no
  type as the argument of `List`. The compiler builds it as an operand
  and runs it; the model rejects it as `invalidatedReference`.
  `r_listinit_lit.mojo.held` waits as a held program: the model accepts
  it but rejects its elaboration.
- `r_ref_getter*`: a late getter passed `ref`. The model rejects it as
  `implicitCopy`, even on its own, as in `rf(m[xs], 1)`, which the
  compiler runs (`r_ref_getter_alone`). Beside an element of the list
  that its getter changes, the compiler reports `invalidatedReference`,
  also in `rf3(xs[0], m[xs])`, where `rf3` copies `xs[0]` into a `var`
  first, so the rule above does not say when such a getter runs.
- `r_opeq_ref_lit*`, `r_recv_ref_lit` and `r_set_mi_getter`: `op=` on
  a late getter with a literal `ref` index, a method of its result, and a
  store through a getter whose index is a late getter, are `notAList` in
  the model.
- `r_two_index_*`: `gv[xs[0], m[xs]]`, a subscript with two indices, is a
  syntax error in the model (#1386).
- `g_i_read_ref_get_st_get` (`notAList`), `g_l_ref_read_glit_opeq`
  (`typeMismatch`): a store or `op=` through a getter whose index is a
  late getter or a literal holding one. `g_i_var_*_opeq`: `op=` through
  a getter that takes its index `var`, which the model rejects.
  `g_i_mut_read_call_opeq`: a call as an index that the getter takes
  `mut`, which the compiler rejects as not mutable and the model runs.
- `r_set_conv_ref_mut_int` `mx[k[0]] = 1`: an element of an `Int` as
  an index that the getter takes `ref` and the setter `mut`. The compiler
  rejects it as `immutablePlace`; the model runs it.
- `r_lit_untyped_move_then_read`: `var l = [s^, s]`, which the compiler
  runs, is `uninitializedUse` in the model.
- `r_setter_int_index_back` and `r_set_conv_mut_getter_index_var`:
  `inca(g[k], 1)`, where the setter of `g` takes `k` `mut` and changes
  it, and `bump(g[g2[k]])`, whose index is stored back through `g2`.
  The model does not store the change back into `k`, nor call the
  setter of `g2`.
- `r_getter_by_name_index` (`notAList`), `r_iter_getter_index`
  (`unknownVariable`) and `r_int_index_beside_mut`
  (`incb(ys[0], k[m[ys]])`, `invalidatedReference`): the compiler runs
  them. In `r_move_beside_getter`, `twod(md[gd[1]], dd^)`, the model
  destroys the moved `dd` at the end of the function, not in the call.
- `r_set_conv_read_ref_written`: `ma2.__setitem__([ys[0]], m[ys])`, the
  setter called by name with a literal it takes `ref`. The compiler
  builds the literal in its turn and runs it; the model rejects it.
- `r_field_lit_*`, `r_bind_getter_ret` and `r_list_getter_elem*`: a
  field of a late getter's result, a `ref` bound to it and an element of
  a list it returns are `notAList` in the model.
- `g_i_ref_read_get_opeq`: `mr[[m[ys]]] += ys[0]`, `op=` through a
  late getter with an index taken `ref` that holds a getter. The
  compiler's setter stores it back through the same index, so `m[ys]`
  runs once; the model builds the literal again, and calls the getter of
  `m` a second time.
- `r_self_getter_store.mojo.held`: `print(gm[mip[ys[0]]])`, where the
  getter of `gm` takes `mip[ys[0]]` `mut`. The compiler stores the index back
  through the setter of `mip`; the model leaves the store out, and
  rejects its elaboration, so it waits as a held program.
- `r_inner_setter*`: `m[sl[0]]`, where the getter of `m` takes `sl[0]`
  `mut`. The compiler stores the temporary back through the setter of
  `sl` once the getter of `m` has run, before the operation runs; the
  model never stores it back, and rejects the elaboration of the programs
  it accepts, so both wait as held programs (`.mojo.held`).
- `i1464_1`: the model does not keep a one-element literal apart from
  the place it reads, and reports `argumentExclusivity`.
- `i1452`: a literal `[k]` of one `Int` is built in its turn, before a
  later getter changes `k`. The model reads it as it reads `k`, after
  the getters.
- `i1539`: a literal that a returned reference points into is built when
  its call loads its operands, after a nested call has changed `k`. The
  model builds it first.
- `i1541`: a literal that reads `c`, then a move of `c` in the index of
  a later getter. The model rejects the program as a use of an
  uninitialized value.
- `i1574`: what a returned reference in the index of an assigned element
  points into dies before the value is evaluated. The model destroys it
  after the value.
- `j_radd_N` and `j_radd_S`: the model types the value as for `x += v`
  into an `Int`, but rejects a value that cannot be copied as
  `implicitCopy` before the misfit, as it does there (Appendix A, #186).
- `k_nested_struct`, `k_nested_struct_place` and `k_nested_struct_set`:
  a store into `s[J][0]`, where `s[J]` is a struct's element read late.
  The compiler reads `J` after the value, and stores the element back
  through the setter. The model rejects these as `notAList`.
- `n_nest_del`: `n[t[d.v]][0] = 3`, where `d` dies once its field is
  read, before the getter runs again to store the element back. The
  model keeps `d` until after the store. With one `Int` level, as in
  `j_del_N`, it agrees.
- `o_refnoset_intelem` and `q_refnoset_*`: `inc(g[p(0)][0], p(3))`,
  where the getter of `g` returns a reference and `g`'s struct has no
  setter. The model takes such a subscript as a place only as a whole
  argument, as the receiver of a struct's method, and under a field or
  an element of the target of `=`. Under a field or an element anywhere
  else, as the target of `op=`, or as the receiver of a list's method,
  it rejects it as `notAList`. That needs a place rooted at a call, made
  during inference, whose key is unique to each occurrence.
- `q_err_int_mut_later`: `inc(n[0], "x")` with `n` immutable. The model
  reports `immutablePlace` while it matches the argument, as it does for
  a plain place. The compiler reports the later misfit first, as for a
  setter's subscript.
- `p_drop_first_*`: `eatc(s[1], k)`, where `s[1]` is stored back and `k`
  is copied for a `var` parameter. The copy's source dies before the
  getter of `s` runs: `del KC 0`, `sget 1`. The model runs the getter
  first.

Next: step 4, the rule modelled once. The index into an `Int` as an
operand is modelled, except as an argument of `String` with two
arguments, and so are the stores and the augmented assignments through a
setter, the late getters passed `mut`, the stores into an `Int` that is
itself a late getter, and `op=` through a getter that returns a mutable
reference. So are the write-backs of every call form, which keep what
they read again alive until they run, the order in which temporaries die
when a call raises, a struct subscript as an overloaded call's `mut`
argument or as a method's receiver, a reference getter with no setter
under a field or an element of the target of `=`, and the references
that a getter invalidates while they are in use. What remains is listed
above: the literals of one `Int`, the literals with no type, the late
getters passed `ref`, the store back of a getter passed `mut` as the
index of another, the owners that die in a nested index, the stores
through a struct's element read late, a reference getter's element
outside the target of `=`, the sources of copies that die before a
getter stored back runs, and a misfit after an immutable `Int` element.

## Folded issues

On 2026-12-17 these single-program issues were closed into this feature. Each `iNNNN` program is the issue's own example, recorded later with the rest.

- #308, Read the places of a literal nested in a literal operand late: `i308_1` to `i308_6`: its two examples recorded on the pin, where the first now runs and the second compares lists with `==`, as the literal no longer converts to an array of arrays and a list has no `>`, and four programs around them
- #1131, Destroy a value before a late getter that shares its literal with a direct read: `i1131`
- #1452, Read a place in a one-element literal in turn with late subscripts: `i1452`
- #1463, Reject a place that a late getter invalidates in calls and operators: `i1463_1` to `i1463_7`. The variant whose getter empties the list is left out, as it does not finish
- #1464, Keep a one-element literal apart from the place it reads: `i1464_1`, `i1464_2`
- #1532, Copy and move one place in the same literal: `i1532.mojo.held`
- #1533, Keep what a returned reference in a late getter's index points into: `i1533.mojo.held`
- #1539, Build a literal that a returned reference points into when the call reads its arguments: `i1539`
- #1541, Accept a move in the index of a subscript read late after a literal that reads the place: `i1541`
- #1550, Read what late getters refer to once all of them have run: `i1550`
- #1566, Read every index into an Int after the value of an assignment: `i1566_1`, `i1566_2`
- #1574, Destroy what a list index last uses when a call returns the index by reference: `i1574`
- #1576, Destroy the holder of an assigned element before the arguments when both are parameters: `i1576`, moved to the destruction feature (#1592)
- #1577, Call the getter of a late index twice when its struct has a setter: `i1577`

A `.mojo.held` program is one that the model accepts but whose
elaboration it then rejects, so the suite's elaboration recheck, which
reads every program under `tests/`, would fail on it. It becomes a
`.mojo` probe in the PR that fixes the model for it.
