# Feature: when a value is destroyed

A feature of the rule loop (#1592)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers when each value dies, the order in which several values die at
one point, and when a struct dies whole or part by part. It builds on the
operand-order feature (#1582), whose five steps say when an operation
uses each of its operands.

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis said that a value dies right after the step that last
uses it, field by field once a part was moved or assigned, and where paths
split. The probes kept the first part, narrowed the field-by-field part to
the parts that an assignment replaces and the fields of a `deinit self`,
and added the order of several deaths at one point and the assignments.

1. **Last use.** A value dies right after the step that last uses it, in
   the steps of the operand-order rule. A value that nothing uses dies
   right after it is made: a variable at its `var`, a result that is
   discarded, a `var` parameter at the start of its function (`b_unused`,
   `t_discard`, `c_par_unused2`). These are uses:
   - reading the value or a part of it, copying it, and storing into a
     part of it (`b_fieldstore`). `_ = x` uses `x` and does not copy it
     (`b_discard`). An operand taken by reference is in use until its
     operation is done (`c_xy_use2`).
   - giving it to a call. An `Int` and any other value that passes in registers is read before the call runs, so in `f(v.n)`
     the value `v` dies before `f`. But a parameter whose declared type is a type parameter, as in `def f[S: Intable](x: S)`
     or the method of a generic struct, takes a reference, and `v` dies after the call (`borrowed_generic*`), in whatever order the call gives its arguments (`lt_*`).
   - a reference to the value or into it: the value stays alive until the
     last use of the reference, whether a `ref` binding, an element, or
     a call that returns a reference with the value in its origin (`k_`,
     `b_idtref`, `l_loop`). A conditional expression whose arms are
     places, `x.n if c else y.n`, is such a reference into either arm: it
     keeps both alive until it is read, and both die then (`e_ternary`,
     `d_*_cond_*`). Arms that are calls make values, and follow rule 2
     (`e_ternarycall`, `t_ternary`). Which conditionals are references is
     the rule of [ternary](../ternary/README.md) (#1753).
   - in a loop, a use in the body counts on every iteration, so a value
     from outside that the body uses dies where the loop exits, by any
     way out (`e_loop_outer`, `e_loop_first`, `e_loop_breakuse`).

   A move (`x^`) ends the value's life in this place: its new owner
   destroys it instead (`b_move`, `l_appendmove`). The assignment of a
   new value to `x` or to a part of it is not a use of the old value
   (rule 4). Nor is returning a reference into a `var` parameter, which
   then dies at the start of its function, unused (`i1186`).

2. **Paths.** Where paths split, a value that one path uses and another
   does not dies on the other path where that path starts, right after the
   condition. That holds at `if`, `elif` and `else`, at each side of `and`
   and `or` (`e_condsecond`, `e_condor`), at the arms of a conditional
   expression, at `break`, `continue` and `return` (`e_ret`,
   `e_loop_continue`), and after a call that may raise inside `try`: the
   path that raises starts in `except`, the other right after the call
   (`r_try`, `r_except`). On the path where an error leaves the function,
   every value dies before it leaves (`r_raise_out`). What the condition itself
   reads for the last time dies first, as the condition ends, and then what only
   the other path uses, whatever their declarations (`e_if_test_last`, `et_*`,
   `eb_*`). A call that never
   returns, such as `exit`, is a rule of [lifetimes](../lifetimes/README.md).
   A condition of literals has one path: `if 7 // 2 == 1`, `if UInt8(255) + 1 == 1` or `if True ^ True`. On a
   number with a type, `//`, `%`, `**`, a conversion such as `Int(UInt8(7))`, a bound such as `Int.MAX`, and every
   operation on floating-point numbers with a type are calls, and leave two paths. So do `and`, `or` and `==` of texts (`constant_tests*`).

3. **Several at one point.** Values whose last use is the same step die
   in this order: first the function's own `var` parameters, the last
   declared first, then the other values, variables and temporaries, the
   last made first (`c_xy_print`, `c_yx_print`, `c_par_four`,
   `c_par_tmp`, `c_tmp_order`). This holds for `print` too (`u_print_param`, and
   `pt_*` in [argument-order](../argument-order/README.md)). Values last used in different steps die
   in the order of those steps, whatever their declarations:
   `print(x.n + y.n)` reads `x`, which dies, then `y` (`c_xy_add`,
   `c_yx_add`). An index into an `Int`, `w.n[d.n]`, reads its base `w.n`
   before its index, so the owner of the base dies first (`a_int_elem_*`).
   The copies that an operation makes for its operands are steps of their
   own, in their order: in `f(a[0], b[0])` with two `var` parameters, `a`
   dies right after `a[0]` is copied and before `b[0]` is, unless a later
   operand reads `a` too (`s_call`, `s_twice`). That holds for a list, a
   tuple, an initializer, a method and an `Int` given to a `var` parameter
   (`s_list`, `s_tuple`, `s_ctor`, `s_method`, `s_int_owned`), across a
   borrowed operand and a nested literal (`s_borrow_mid`,
   `s_nested_list*`). What is borrowed, or read by value, is read after
   every copy (`s_int_read`, `s_borrowed`).

4. **Assignment.** The old value of the target dies after its own last
   use, which may be statements before the assignment: `var x = T(3)`
   that the program assigns before it reads `x` dies at once (`d_var_*`).
   - A part that an assignment replaces, a field at any depth, dies on
     its own, and the rest of the struct dies whole later (`f_assign`,
     `f_q_assign`, `d_field_*`, `g_reassign`).
   - An element of a list cannot die before the store that replaces it,
     so it dies right before the new value is written (`d_elem_*`,
     `l_list_set`). A value made by a call, such as a function's result,
     a constructor or the copy of a place, is written in place by that
     call, so the old element dies before that call starts, after the
     calls nested in its operands and in the index (`d_elem_mk_n`,
     `d_elem_idxcall`, `d_elem_ctorread`, `d_elem_idt_n`), and before the
     copy initializer of a copied place (`d_elem_copyinit`). When the
     call's operands read the same list, the call writes its result
     elsewhere, and the old element dies once the call is done
     (`d_elem_self_n`, `d_elem_other`).
   - A call that writes its result in place is done when the result is
     stored, so what it borrowed dies there, together with the target
     when the program does not use the target again, in the order of rule
     3 (`d_var_ra_n`, `d_var_ra_n_decl`, `c_par_elem`, `i1576`).
   - An assignment to the whole of a value replaces it whole: the old value
     dies whole after its last use, before the new value is made. In
     `__init__`, `self` is whole once every field is set (`g_whole`,
     `g_whole_unused`, `i673`). In a method that takes `deinit self`, the
     old value's `__deinit__` runs, and the new value then dies field by
     field (`h_consume_whole*`, `i918`).

5. **Whole and parts.** A struct dies whole, after the last use of any of
   its parts: its `__deinit__` runs, if it declares one, then its fields
   die in the order of their declaration, each by this same rule. A list
   dies with its elements, first to last (`f_readb`, `f_readba`,
   `f_w_readb`, `f_q_read`, `l_read`). Parts die on their own only in
   three cases:
   - a part that an assignment replaces (rule 4);
   - a field of a `deinit self`, in `__deinit__` or in a method that takes
     `deinit self`: each field of `self` dies on its own after its last
     use, and one never used at the start, in the order of declaration. A
     field that is itself a struct dies whole, and a use of `self` whole,
     such as a method call, uses every field (`h_deinit_*`, `h_consume_*`,
     `i1002`);
   - a part moved out, `p.a^`, which must be given a value again before
     the struct is used whole or dies, on every path (`f_moverefill`,
     `f_br_move_then_refill_after`, `f_q_moverefill`).

   So in `q.a = C(5)` and then `take(q.a^)`, after which nothing uses `q`, the old `q` dies
   whole before the store, since the rest could not die on its own later. That
   is after its last use before the store, or where paths split, on each of them (`whole_deaths*`).
   It must hold all of its parts there.

   A struct cannot die whole, or be used whole, while a part holds no
   value: the compiler rejects the program as `partiallyDestroyed`, for a
   struct with or without a `__deinit__` (`f_move_noref`, `f_moveboth`,
   `f_w_move`, `f_move_usedlater`, `j_ret_field_move`, `i1141_1`). A
   struct whose fields were set one by one cannot be moved whole either
   (`f_build_move`, `uninitializedUse`).

   Where paths split, a part can die on its own on one path while another
   path replaces whole the value that holds it only when that value is the
   variable itself (`f_br_assign_whole`, `f_q_assign_br_q`). When it is a
   field, as in `q.p = P(...)` on one path and `q.p.a` replaced after the
   paths join, the compiler rejects the program as `partiallyDestroyed`
   (`f_q_assign_br`, `i800`). On a single path the same stores are
   accepted (`f_q_store_whole_part`), and so they are when both paths
   assign the field whole (`f_q_assign_both`). The whole rule, with loops,
   errors and the types it leaves out: [split-paths](../split-paths/README.md).

6. **Returns.** `return x`, where `x` is a local variable or a `var`
   parameter of a type that can be copied, copies `x`, which then dies
   (`j_ret_local`, `j_ret_var_param`, `i249`); `return x^` moves it
   (`j_ret_local_move`). A type that cannot be copied must be moved:
   `return x` is `implicitCopy` (`j_ret_local_m_plain`). A call's result,
   returned or assigned, is made in the place it goes to (`j_ret_temp`).

7. **Results that nothing uses.** A call builds its result in the new
   variable that it initializes, so when nothing uses the variable, the
   result dies as the call ends: after the `var` parameters that die there,
   and before the temporaries that the call borrowed (`un_two`,
   `un_params`, `un_param_temp`). So does the result of a call that is a
   statement (`un_statement`). A method, an initializer, an operator, a
   getter, `x.copy()` and `List[T](x)` are calls like any other (`un_method`,
   `un_init`, `un_operator`, `un_getter`, `un_copy*`, `un_list_of*`), and an
   operand that raises changes nothing (`un_raising_arg`). The temporaries die
   first, by rule 3, in these cases:
   - the result is assigned to a variable declared before, with a value or without
     one, or discarded with `_ = ` (`un_later`, `un_assigned`,
     `un_discard`, `un_copy_later`);
   - the call itself may raise: its result moves into the variable once it
     has returned (`un_raising_call`, `un_raising_try`);
   - the value is a literal or a conditional expression, with the call
     inside it (`un_list`, `un_tuple`, `un_condexpr`);
   - some path still uses the variable (`un_one_path`, `un_other_path`).

The compiler destroys a struct whose fields were not all set as if every
field held a value, and prints what an unset field happens to hold (a
compiler bug). No probe records it, since its output changes from run to
run: `var p: P` with only `p.a` set, then used and left to die.

## Probes

Each program prints when a value is made (`new N`) and when it dies
(`del N`), with markers between the statements, so the order of the
lines shows when each value dies. `T` can be copied, `M` cannot, `P` is
a struct of two `T` with no `__deinit__`, `W` one with a `__deinit__`
that prints `wdel`, and `Q` holds a `P` and a `T`. `use` borrows,
`take` takes a `var` parameter, `mk` and `r` return a new `T`, and `idt`
returns a reference to its argument.

- `af_KIND`: a field that an assignment replaced is the argument of a call beside other fields. The rule
  gives each result, but the model stops on some: after `p.a = 4`, `print(f(p.a), p.b)` prints both fields, and
  the model destroys a partly built `P` (#2501). No probe
  can record that yet: the elaboration recheck fails for each program that the model accepts and then stops on.
  [A comment on #2501](https://github.com/pmatos/mojo-grimoire/issues/2501#issuecomment-8267929866) has the text and the
  results of the eight programs.
- `b_KIND`: one value, `x`, last used in one way: unused, borrowed,
  copied, moved, a field read or stored, a method, `_ = x`, a reference,
  a condition, a loop's range. `b_m_KIND` are the same with `M`.
- `c_xy_KIND` and `c_yx_KIND`: two values, `x` and `y`, last used in one
  statement: a call that borrows both, `print`, `+`, `<`, copies and moves
  into `var` parameters, a method, nested calls, literals, a construction.
  `xy` declares `x` first and `yx` declares `y` first, so the order of
  their deaths tells the declaration from the operand order. `c3_*` use
  three values, `c_tmp_*` temporaries and `c_par_*` parameters with
  locals and temporaries.
- `d_TARGET_VALUE_U`: an assignment to a variable (`var`), a field
  (`field`) or an element of a list (`elem`), of a call (`mk`), a
  constructor (`ctor`), a copy (`copy`, `copylive` when the source is used
  later), a move (`move`), a call that borrows a value that then dies
  (`ra`) or lives on (`ralive`), a call that reads the target (`self`), a
  copy through a returned reference (`idt`) and a conditional expression
  (`cond`). `U` is `u` when the target is used later, `n` when not;
  `d_*_ra_n_decl` declare the borrowed value first. The other `d_` probes
  are a value made later, assigned twice, swapped, and calls in the index.
- `e_KIND`: a function called with `True` and with `False`, where paths
  split at `if`, `elif`, `and`, `or`, a conditional expression and
  `return`. `e_loop_*` are loops, with `break`, `continue` and values made
  in the body.
- `r_*`: `try` and `except` around a call that raises on `True`.
- `f_*`: the parts of a `P`, read, moved out and refilled, assigned, and
  moved whole; `f_w_*` with a `W`, `f_q_*` with the nested `Q`, `f_br_*`
  where paths split, and `f_build*` with a `P` set field by field.
- `g_*`: `self` in an `__init__`, assigned field by field, used, and
  assigned whole.
- `h_deinit_*`: the fields of `self` in `__deinit__`, and `h_consume_*`
  in a method that takes `deinit self`.
- `t_*`: temporaries, the results of calls, used once.
- `u_*`: the temporaries of a call whose result is never used, or used
  later, and a read in dead code. `un_*`, in one cases file, are the calls
  of rule 7.
- `j_*`: `var`, `mut` and borrowed parameters, and the values a function
  returns.
- `k_*`: references, which keep what they refer to alive.
- `l_*`: lists and literals of elements, their death and their elements.
- `s_*`: the owners of parts that one operation copies, found while
  modelling tuples (#1332), and `l_array_*`: loops over arrays.
- `w_*`: values written as text. `print` and `String(…)` borrow what they
  write, and copy nothing (`w_struct`, `w_list`). `String(…)` calls each
  writer twice, `print` once (`w_string_twice`, `w_print_once`). A list
  whose elements cannot be copied is `violatedConstraint`, in a field or
  an element of a tuple too (`w_list_uncopyable`,
  `w_uncopyable_in_*`), but an array of them can be written
  (`w_array_uncopyable`).
- `a_int_elem_owners`: `print(w.n[d.v])`, where `w` and `d` die once
  the element of an `Int` is read. The owner of the base dies before the
  owner of the index. Found in the review of the first step-4 PR of the
  operand-order feature (#1582). `a_int_elem_owners_rev` and
  `a_int_elem_owners_t` declare the two in either order, and
  `a_int_elem_call` indexes with a call.
- `bg_*`: arguments for parameters whose type is a type parameter. `ct_*`: conditions with a constant value, of each
  kind of number, text and operator. `wd_*`: a struct whose parts are stored and moved, one after another and on several paths.

The programs of the folded issues, below, were copied as they were;
those that use a name they do not declare are rejected as
`unknownVariable`, and the probes above cover what each issue was about.

## Status

Every probe is recorded, and the rule above explains each result. The model agrees on all but
three of `whole_deaths_3`, which it rejects as `partiallyDestroyed` (#2501): a struct that a pointer refers to dies whole before
the store too, once nothing reads the pointer any more (`wd_x_pointer_*`), and so does one that another path only reads (`wd_x_other_reads`).
`l_source_moved_set.mojo.held`, a loop over a list literal that a variable moved into, runs right, but
its elaboration does not pass its own check (#1866), so it is held back, as below.

## Folded issues

- #156, Accept a struct built field by field and wholly moved out on one path, assigned whole on the other: `i156_1`, `i156_2`
- #162, Destroy the self of __init__ after its last use before it is assigned whole: `i162`
- #249, Copy a returned local variable and destroy it, as the compiler does: `i249`
- #673, interp: destroy the old self after its last use inside a returned expression: `i673`
- #798, Destroy a field kept on one branch at its last use when the other branch moves it out: `i798`
- #800, Reject a replaced field that dies out of the middle of a value another path assigns whole: `i800`
- #918, Destroy the old value of a deinit self assigned whole before any use at entry: `i918`
- #1002, Accept moving a refilled part out of a field of a deinit self as the compiler does: `i1002`
- #1141, Handle whole replacement after overwriting and moving the only initialized field: `i1141_1`, `i1141_2`
- #1186, Destroy a var parameter in a reference's origin at its last use, as the compiler does: `i1186`
- #1254, Destroy the values of a literal in the order of their last read: `i1254`
- #1573, Destroy a field once when one branch reads it into an element and the other assigns it: `i1573`
- #1576, Destroy the holder of an assigned element before the arguments when both are parameters: `i1576`, moved here from the operand-order feature (#1582) on 2026-12-18, as it is about the order of two deaths at one point
- #1578, Destroy the rest of a variable whose assigned field dies inside a larger expression: `i1578`
- #1587, Reject a store to a field of a value that was never initialized: `i1587`

`u_cond_read_store`, `e_or_test_store` and `e_part_and_copy` have no issue:
generated programs found them (#1793, #1866). In the first, an `if` reads a
field in its test and assigns that field in its block, and the whole variable
is assigned later. On the path that skips the block, the old value dies whole.
The model once destroyed only its field: a variable that ends where paths
split, or at an operation, must be whole there (rule 5), so its parts now live
until then. These two and `i1573` and `i1578` were held back until then.

A `.mojo.held` program is one that the model accepts but whose elaboration
it then rejects (`u_call_then_part`, `u_method_part`), so the suite's elaboration recheck,
which reads every program under `tests/`, would fail on it. It becomes a
`.mojo` probe in the PR that fixes the model for it.
