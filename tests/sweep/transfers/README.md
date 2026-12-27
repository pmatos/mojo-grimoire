# Feature: copy, move or borrow

A feature of the rule loop (#1594)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers what passing, binding, assigning or returning a value does with
it: whether the destination gets a copy, takes the value itself, or
borrows the place it lives in, and what is left of the source afterwards.
When a value dies belongs to the destruction feature, #1592, and the order
in which one operation takes its operands to operand order, #1582: the
probes print both, but this rule only says which copies, moves and borrows
there are.

## Rule

This rule explains the recorded result of every probe in this folder.
Applied mechanically to the 782 probes of the main family (`TY_DEST_SRC`,
below), it predicts each one's recorded result, rejection class or
printed lines, exactly.

**Sources.** A *place* is a variable, a parameter, a field of a place, an
element of a list, or a reference: a `ref` binding or a call that returns
a reference. Any other expression gives a *value*: a call that returns a
value, such as `mk()` or `x.copy()`, a construction, a literal, or a late
getter's result. A *transfer* is a place followed by `^`.

**Destinations.** A destination *owns* what it is given, or *borrows* it:

- Owning: a `var` parameter, a `deinit` parameter, a `var self` or
  `deinit self` receiver, a `var` binding, an assignment, an element of
  a list literal, `return`, and a parameter of a `@fieldwise_init`
  initializer, except the one below.
- Borrowing: a read parameter (no convention), a `mut` or `ref`
  parameter, a `self`, `mut self` or `ref self` receiver, a `ref`
  binding, a `for` loop over a list without `^`. A `@fieldwise_init`
  initializer borrows a field whose type is register-passable and has no
  destructor (`tr_fw_*`), and copies it into the field.

**What the destination gets.**

1. A value goes to any destination as it is, with no copy. A borrowing
   destination borrows it as a temporary, which lives until the
   destination's last use (`ic_rb_mk`, i124). It cannot be passed `mut`
   (`immutablePlace`, `ic_mu_mk`). The temporary of a `ref` binding may
   change (i124, `rv_cmut`). It stays a reference: an owning destination that is given
   its name, or a part of it, gets a copy even at the last use, and then the
   temporary dies (`rf_*`, `rg_*`). A `ref` binding cannot hold a value of a
   register-passable type, `Int`, `Bool` or a register-passable struct,
   that a function, a method or an initializer returns, the program's or
   a built-in one, nor a literal or an operator's result
   (`escapingReference`, `rp_rb_mk`, `rp_rb_ctor`, `rp_rb_dupf`,
   `rp_rb_dupm`, `rv_fi`, `rv_intlit`, `rv_arith`, `rv_lenl`, `rv_xget`);
   a copy, `x.copy()` or `T(copy=x)`, or the result of a generic function
   it can hold (`rp_rb_cp`, `rp_rb_copykw`, `rp_rb_cpg`, `rv_kcopy`,
   `rv_gint`), as it can that of a function that raises, and what a
   collection held (`mo_s_*`): these are given in memory.
2. A place given to a borrowing destination is borrowed: nothing is
   copied, and a `mut` parameter changes the place itself (`ic_mu_x_u`).
3. A place given to an owning destination is copied. The type must be
   `ImplicitlyCopyable`, or the program is rejected with `implicitCopy`,
   wherever the place is used last (`co_va_x`, `mo_va_x`, `ret_mo_loc`,
   `br_mo_ifelse_last`). The one exception is a move: when this is the
   last use of a variable or a `var` parameter itself, not of a field, an
   element or a reference to it, the value moves instead of being copied,
   unless its copy is a bit copy of a type that is not register-passable
   (a struct with no copy initializer of its own whose fields are all
   trivial, such as `Int`) or its type is a parameter of generic code
   (point 8 of [generic-structs](../generic-structs/README.md)). So `rp_va_x`, `ls_va_x` (a `String` field),
   `ret_rp_loc` and `cc_va_x` (its own copy initializer) move, while
   `ic_va_x`, `ret_ic_loc` and `cv_va_x` (its own move initializer only)
   copy. The source of a copy dies right after the copy when that was its
   last use. When one operation takes the variable several times and that
   is its last use, only the last destination gets the value itself, and
   the others get copies: `f(x, x)` copies `x` once (`mt_fn2`, `mt_fn3`,
   `mt_ctor`, `mt_list`), while a field is copied each time (`mt_field`).
   A field of a variable that the program assigns before it reads it again
   counts as a variable of its own here: its last use before `h.t = …`
   moves (`fr_take`, `fr_take_mid`, `fr_var`, `fr_self`, `cf_field_last*`),
   one inside a branch too (`fr_branch`). It does not when nothing is
   assigned, the whole `h` is, or the field is on one branch only
   (`fr_take_noassign`, `fr_whole`, `cf_field_last_whole`,
   `cf_field_branch`). When the same operation still reads another part of
   the variable after the field's turn, the field moves into a temporary in the
   turn of a copy, and once more to its destination: `f(h.t, h.n)`
   (`fl_other_*`, `fl_both`, `fl_own_n`, `fl_three_un`). It moves once when
   nothing else is read, when a value was made of the other part before
   (`fl_num_other`), or when the other part was copied before (`fl_both_r`,
   `fl_recv_u`). When another operand reads the field itself, it is copied
   (`fl_borrow_same`, `fl_getref_same`); taken several times, it moves into the
   last destination (`fl_twice`). `h.u = h.t` moves too (`fl_assign_u`,
   `fl_swap`), and so does `return h.t` when a `finally` assigns `h.t`
   (`fl_finally`). A copy into a field that is assigned again before it is read
   is not made (`cf_store_replaced*`, `fl_unread*`). The type must be copyable all the same
   (`cf_field_last_M`). A reference to a variable, even one that a method
   returns, is always copied (`cf_ref_last`).
   The receiver of a `var self` method is such a destination, read before
   the arguments: a variable at its last use moves there (`lr_last`,
   `lr_twice`, `lr_store_self`), also when an argument makes a value from
   it (`lr_computed`, `lr_made_arg`, `lr_nested`). It is copied when an
   argument borrows it, reads a part of it or takes the value itself
   (`lr_borrowed`, `lr_read_late`, `lr_own_twice`), and so is a field
   (`lr_field`).
   A value copied from the reference that a call returns is copied once
   the call is done, and what it points into dies right after the copy
   when nothing uses it later, before the next operand is copied
   (`cr_arg`, `cr_tuple`). Stored in an element or through a `ref`, the
   old value there dies between the call and the copy (`cr_elem`,
   `cr_ref`); if the call raises, it stays (`cr_raises`). It dies last of
   all when the reference may point into the same list
   (`cr_elem_overlap`). A whole variable or a field gives up its old
   value before the call, when nothing reads it (`cr_set`, `cr_field`).
   A copy that only fills a whole variable is not made when nothing uses
   what the variable then holds, on any path, before it is assigned again
   or ends (`cu_var`, `cu_set`, `cu_reassigned`, `cu_loop_unread`,
   `cu_field`, `cu_refcall`), the variable of a `for var` over a borrowed
   list included (`cu_loop_copies`). Reading it, changing it or a part of it,
   `_ = y` and copying it on are uses (`cu_store_part`, `cu_method`,
   `cu_discard`, `cu_chain`), and one on a single path is enough
   (`cu_branch`); a `ref` to it that is not read is not (`cu_ref`). In a
   generic function such a copy of a value of its type parameter is made,
   and dies at once (`cu_generic`), and so is one of a type whose copy only
   copies bytes, such as a struct of numbers and of `Optional`s of numbers
   (`cu_optional`). The
   type must be copyable all the same (`cu_not_copyable`). `x.copy()`, a
   `var` parameter, and a field or an element that is assigned get their
   copy, read or not (`cu_copy_call`, `cu_var_arg`, `cu_store_field`).
   A field that is assigned again before anything uses it is like a
   variable, and gets no copy (`cf_store_replaced*`,
   `cf_store_member_replaced`); an element gets one (`cf_elem_replaced`).
   `x = x` and `h.t = h.t` copy nothing (`cf_set_self`, `cf_store_self*`).
   Whether a value is built in its target or moves there is in
   [assigned-values](../assigned-values/README.md).
4. A transfer `p^` given to an owning destination takes the value out of
   `p` with no copy, and leaves `p` uninitialized: reading it later is
   `uninitializedUse` (`ic_va_xT_u`) until it is assigned again
   (`br_ic_reinit`). This holds for every type, `Int`-like trivial ones
   included (`tr_va_xT_u`). When `p` is a field, the value that holds it
   must have the field assigned again before it is used whole or dies
   (`fm_ic_reinit_field`); otherwise the program is rejected with
   `partiallyDestroyed` (`ic_va_fT`, `fm_ic_reinit_whole`). Inside a
   `deinit self` method a field may be moved out freely
   (`fm_ic_deinit_self`).
5. A transfer given to a borrowing destination is a read-only borrow of
   the place: nothing moves, `p` stays initialized (`ic_rd_xT_u`,
   `ic_rb_fT_u`, i1412, i1559), and passing it `mut` is
   `immutablePlace` (`ic_mu_xT`). The call is still a use of `p`, so
   `p` dies after it when it is not used later (`ic_rd_xT`), also where the
   call names a place, `f(p^).n`, or its receiver is a reference (`bt_*`). So does a part
   read from a transfer in parentheses: `(x^).n`, `(xs^)[0]` and `(xs^)[1:]`
   read from `x` and `xs`, which stay initialized (`bp_*`). To assign to
   such a part is `immutablePlace` (`bp_7`), and to move it out,
   `(h^).t^`, is `partiallyDestroyed` (`bp_6`).
6. Only a variable, a parameter or a field can be transferred. A
   transfer out of an element of a list, a `ref` binding or a call that
   returns a reference is `transferFromElement`, whatever the
   destination (`ic_va_eT`, `ic_rd_rT`, `ic_rb_rcT`), and so is `^` on a
   value, such as a late getter's result (`sb_ic_lg_vaT`), or on a
   subscript of a struct whose getter returns a reference (`sb_ic_rg_vaT`).
   What an `Optional` that a call gives holds, `f()[]^`, is
   `transferFromBorrowed` instead (`uk_c_fopt`, `uk_c_fvar`).
7. A call on a line of its own that returns a reference copies nothing. It may
   refer to a value that only this line makes, or to a part of one: a lane of a
   number, a field of what a call gives, or what a method of such a value refers
   to. The value then dies after the line (`uk_s*`, `uk_b_st*`, i1525).

**One place, two operands.** While a call runs, a place that one argument
borrows mutably (`mut`, a mutable `ref`, or `mut self`) cannot also be
another argument that refers to it, borrowed or transferred
(`argumentExclusivity`, `al_ic_mm_xx`, `al_ic_mr_xx`, `al_ic_fm_xx`,
`al_ic_self_xx`), and a transfer cannot also be borrowed, even
read-only (`al_ic_rv_xxT_n`, `dn_ic_take_self`). A copy does not count:
`h(x, x)` with `mut a, var b`, and `h(x^, x)` with two `var` parameters
are accepted, the copy taken before the move (`al_ic_mv_xx`,
`al_ic_vv_xTx_n`). Places overlap when they are the same variable or
field, a reference and the place it points into (`al_ic_mr_xrc`,
`al_ic_mr_xr`), or any two elements of one list (`al_ic_mm_ee`).
Different fields of one value do not (`al_ic_mm_tu_n`, `al_ic_self_tu`).
What a call or a list literal makes for an element is built there, so neither may
take the value that holds the element: `x.xs[0].xs = [x^]` (`in_*`, i1303).

**Consumed arguments.** A `deinit` argument and a `deinit self` receiver
are given as to a `var` parameter: a place is copied (`dn_ic_take_x`,
`dn_ic_done_x`), `implicitCopy` for a type that cannot be
(`dn_mo_done_x`). The callee then ends the value without running its
destructor: no `del` line is printed for it, though its fields still die
one by one (`dn_ic_init`).

**Loops.** `for e in xs` and `for ref e in xs` borrow each element
(`lp_ic_for`, `lp_ic_forref`), and need a copyable element
(`violatedConstraint`, `lp_mo_for`); `for var e in xs` copies each element
(`lp_ic_forvar`, `implicitCopy` in `lp_mo_forvar`); `for e in xs^` and
`for var e in xs^` move each element out, by the move initializer
(`lp_cm_forT`, `lp_cm_forvarT`), and leave `xs` uninitialized
(`lp_ic_forT`, `lp_ic_forvarT_u`). `for var` may change its variable, and
`for ref` the element where the list may change (`lp_int_forvar`,
`lp_int_forref`; `immutablePlace` over a `read` list,
`lp_ic_forref_rd`). Over a range, `for var` and `for ref` both bind a
variable that may change (`lp_rg_forvar`, `lp_rg_forref`). A new value for
the element of `for ref` ends every other reference into the list
(`lp_ref_assigned`).

**Paths.** Rule 4 holds per path: a variable moved on one path of an `if`,
in a loop body without being assigned again, or in a `try` body is
uninitialized after it (`br_ic_if_T_u`, `br_ic_loop_T`, `br_ic_try_T_u`).
A use that is the last on its path only is still a copy (rule 3,
`br_ic_ifelse_last`).

**Copy and move initializers.** A type's own initializers show where
copies and moves happen (`cm_*`, `cc_*`, `cv_*`, `rc_*`). A copy runs the
copy initializer, `copy 1` with the probes' `n + 10`. A move runs the move
initializer into a binding, a field or a list (`cm_vb_x`, `cm_fw_x`), but
a `var` parameter takes the value where it is, with neither
(`cm_va_x`, `ret_cm_va`). A value built for a field of a
`@fieldwise_init` or for a list literal is moved once more into place
(`cm_fw_mk`, `cm_fw_x_u`). Register-passable types cannot declare a move
initializer.

## Probes

Each program prints `go` before the operation, `in N` where the
destination reads the value, `after`, and `then N` where the source is
read again; every value's destructor prints `del N`. A copy is a second
`del` of the same value.

- `TY_DEST_SRC` and `TY_DEST_SRC_u`, the main family: `_u` reads the
  source again after the operation.
  - `TY`, the value's type, a struct `T` with one `Int` field `n`:
    `ic` `ImplicitlyCopyable`, `co` `Copyable`, `mo` `Movable`, `rp`
    `ImplicitlyCopyable, RegisterPassable`, each with a destructor that
    prints; `tr` and `tc` are `rp` and `ic` with no destructor; `ls` adds
    a `String` field. `cm` declares its own copy and move initializers,
    `cc` a copy initializer only, `cv` a move initializer only, `rc` is
    `rp` with its own copy initializer.
  - `DEST`: `va` a `var` parameter, `rd` a read parameter, `mu` a `mut`
    parameter (which adds 100), `rf` a `ref` parameter, `vb` `var y = …`,
    `rb` `ref y = …`, `as` `y = …` to an existing variable, `fw` a
    `@fieldwise_init` construction `P(…)`, `li` a list literal `[…]`.
  - `SRC`: `x` a variable, `f` a field `p0.t`, `e` an element `xs[0]`,
    `rc` a call that returns a reference, `idr(x)`, `r` a `ref` binding to
    `x`; each with `T` added is its transfer, `x^`, `p0.t^`, `xs[0]^`,
    `idr(x)^`, `r^`. `mk` a call that returns a value, `cp` `x.copy()`.
    `ctor`, `dupf`, `dupm`, `copykw` and `cpg` are values bound with
    `ref`: `T(5)`, a function, a method, `T(copy=x)` and a generic
    function.
- `ret_TY_NAME`: a function's `return`: of a local variable (`loc`,
  `locT` with `^`), of a read, `ref`, `mut` or `var` parameter (`rd`,
  `ref`, `mu`, `va`, `vaT`, `vaU` after a copy of it), of a field of a
  read or a `var` parameter (`fld`, `vfld`, `fldT`).
- `al_TY_SIG_ARGS`: one value given to two parameters of `h`, whose
  conventions `SIG` names (`m` `mut`, `r` read, `v` `var`, `f` `ref`), and
  `al_TY_self_*` a method given its own receiver. `_n` reads nothing
  after the call; `tu` are two fields of one value.
- `dn_TY_*`: `take(self, deinit o: Self)`, `done(deinit self)`,
  `own(var self)`, and an initializer with a `deinit` parameter (`init`).
- `fm_TY_*`: a field moved out, then assigned again (`reinit_field`), the
  whole value assigned (`reinit_whole`) or used (`then_whole`), and fields
  moved out of `deinit self` (`deinit_self`).
- `lp_TY_*`: `for` loops over a list: `for`, `forref`, `forvar`,
  `forvarT` and `forT` (over `xs^`); `lp_int_*` over a list of `Int`,
  `lp_rg_*` over a range, `lp_ic_forref_rd*` over a `read` list.
- `br_TY_*`: a transfer or a last use inside `if`, `else`, a loop,
  `while` or `try`, and a variable assigned again after a move.
- `sb_TY_*`: subscripts of a struct, `lg` a late getter (a getter that
  returns a value, with a setter) and `rg` a getter that returns a
  reference, as each kind of destination, and assigned to.
- `rr_ic_*`: an assignment to a call that returns a reference (#1010).
- `rv_NAME`: `ref y = …` bound to a value of each kind: a function's
  `Int`, `Bool`, `T` (`rp`) or register-passable `Q` result (`fi`, `fb`,
  `ft`, `fq`), a literal (`intlit`, `boollit`, `listlit`), an operator
  (`arith`, `cmp`, `not`, `scat`), `Int(5)` and `len(l)`, a method's
  result (`xget`, `ctee`), a construction (`qctor`, `cmut`), copies
  (`kcopy`, `scopy`, `lcopy`, `ccopy`, `qcopy`, `ccopyT`, `tmut`,
  `xfield`) and a generic function's result (`gint`, `gT`, `gC`).

- `mt_*`: a variable given to several owning destinations of one operation.
- `fr_*`: the last use of a field that the program assigns, or does not,
  before it reads it again, with a `V` whose copy and move initializers
  print.
- `cu_*`: a copy into a variable that nothing uses, with a `T` whose copy
  initializer prints.
- `cf_*`: a field that is replaced after its last use, or before any use,
  with `T`, `H` and the functions of `fields.template`. Found while
  probing [members](../members-places/README.md) (#1599).
- `fl_*`: a field at its last use before the program assigns it, alone and
  beside other operands, with `field_moves*.template`, whose copy and move
  initializers print.
- `lr_*`: a variable or a field as the receiver of a `var self` method,
  at its last use or not, and `lr_raises`, whose method raises.
- `cr_*`: a value copied from the reference that a call returns, to each
  kind of destination. Both found with random programs over
  [Optional](../optional/README.md) (#1332).
- `bp_*`: parts of a transfer in parentheses.
- `in_*`: a new value for an element of the value that is given away (`inside.template`).
- `uk_*`: with `unkept.template`, calls that return a reference which nothing uses (`uk_s*`,
  `uk_b_*`), and `^` on what a call's result holds (`uk_c_*`, `uk_t*`).

## Disagreements with the model

The model agrees with all but one of the recorded probes here. `rg_12` is listed under #1594:
a generic copy at the last use of a reference that another overload with the same
variable name copies is made in both.

## Folded issues

- #124, Bind ref r = e to a temporary when e is a value, as the compiler does: `i124`
- #658, Follow the compiler on deinit arguments in calls and on initializers: `dn_*_take_*`, `dn_*_init`
- #758, Record a typed literal's element transfers as moved: `i758_1`, `i758_2`
- #1010, Assign through a call that returns a reference: `rr_ic_*`
- #1034, A list's unsafe_get with a 'not' index on an Int __bool__ is a copy, not a reference: `i1034`
- #1187, Call a reference function as a statement without copying, as the compiler does: `i1187`
- #1192, Check overlapping print arguments read through a reference with mutable origins: `i1192`
- #1204, Accept ref [self] on a deinit self method, as the compiler does: `i1204`
- #1272, Reject an argument moved into a call that builds its result inside that argument: `i1272`
- #1303, Reject a list literal that moves a place holding its destination: `i1303`
- #1412, Borrow a transfer passed to a parameter that does not own it: `i1412`
- #1525, Accept a standalone reference call on the sole lane of an Int: `i1525`
- #1549, Move a register-passable value at its last copy instead of destroying it: `i1549`
- #1559, Borrow a transferred register-passable value in a fieldwise construction: `i1559`
