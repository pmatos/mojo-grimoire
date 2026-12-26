# Feature: members, receivers and subscripts as places

A feature of the rule loop (#1599)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It covers a field, an element or a method taken from something that is not
a variable, such as `mk(1).n`, a part of what a struct's subscript gives,
`r[i].n`, a member named on the struct, `P.get(p)`, and what an `out`
parameter is. It combines with settled rules: the five steps of an
operation ([operand-order](../operand-order/README.md), #1582), copies and
moves ([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592) and raising
([raising](../raising/README.md), #1593).

## Rule

This rule explains the recorded result of every probe in this folder and
in [struct-subscripts](../struct-subscripts/README.md) (steps 1 to 3 of
the loop). The hypothesis said that members are read and
written as places whatever value they are reached from. The probes kept
that for reading. A value itself cannot be changed, and a part of a
subscript with a setter is changed in a copy, which is then stored back.

1. **A value is held in a temporary.** When a member is taken from a
   value, the value is held in a hidden variable, made when the call that
   gives it runs, in step 1. The member is then a place in that variable,
   as `h.t` is in a variable `h`. This is so for the result of a function,
   a method or an operator, a construction, a copy and a transfer, with or
   without parentheses, for a value of any type, `Int`, `String` and lists
   included, and at any depth: `mk(1).n`, `T(1).get()`, `(-t).n`,
   `x.copy().t`, `x^.n`, `mkh(1).t.next().n`, `ml(5)[1].n`, `num(4)[0]`,
   `(4).__add__(3)` (`b_*`, `m_*`, `s_*`, `d_chain*`, `t_deep_*`). A
   parenthesized place is still that place (`b_parplace_*`,
   `q_store_paren`).
   Everything else about the member follows from the settled rules:
   - An owning destination copies it, as it copies any field:
     `var y = mkh(1).t` copies `t`, and is `implicitCopy` when the type
     cannot be (`f_*_va`, `f_*_vb`, `f_*_as`, `f_*_li`, `f_*_fw`,
     `f_*_ret`, `m_field_own`, `s_list_va`). The value does not give its
     part away, although nothing else can use it. A copy that nothing
     reads is not made (`q_unread`).
   - `^` moves it out, and then the rest of the temporary cannot die:
     `partiallyDestroyed` (`f_*_vaT`, `f_*_vbT`, `e_move_field_own`). To a
     borrowing destination it is a borrow, as always (`f_*_rdT`,
     `e_move_field_get`).
   - The temporary dies whole after the last use of any part of it, its
     parts in order. A part read by value, for an `Int` parameter, an
     operator or a condition, is last used in step 3, before the call runs
     (`d_nested_arg`, `d_if`, `d_add`, `t_n_then_call`); one that is
     borrowed, by `print` too, when the call is done (`d_two_args`,
     `f_*_rd`). Of several temporaries that die at one point the last made
     dies first, and before any local made earlier (`d_order_local`,
     `t_two_refs`).
   - `ref r = mkh(1).t` keeps the whole temporary alive until the last use
     of `r`, and `r` can be changed (`d_ref_bind_*`, `t_ref_*`,
     `s_list_rb`). So `ref r = mkh(1).n` is accepted where `ref r` to a
     function's `Int` is `escapingReference` (`q_ref_to_method_int`).
   - A method that returns a reference to its receiver, or a function that
     returns one to its argument, gives a place in the temporary
     (`d_ref_method`, `d_ref_chain`, `e_ref_from_temp_return`).
   - A function with the result `ref [_] T` cannot return a part of a
     temporary, an error with no class yet (`d_return_ref`).
   - `for x in mkh(5).l` borrows the elements, which die together after
     the loop, while `for x in ml(5)`, over a value itself, moves each one
     out (`s_list_for_*`).
   - On an error edge the temporary is a temporary of its statement
     (`t_try*`).
2. **A temporary cannot be changed** in the expression that made it. An
   assignment to a part of it, an augmented one included, a method or a
   getter that takes `mut self`, and passing a part of it `mut` are
   `immutablePlace` (`e_store_*`, `m_*_set`, `m_*_aug`, `m_*_bump`,
   `f_*_mu`, `r_mut_get`, `s_list_append`, `t_opt_take`), through a
   reference into it too (`e_store_me_value`, `t_builder_mut`). When the
   method is overloaded, it is `noMatchingMethod` (`e_mut_overload`,
   `s_list_pop`). A method that takes `var self` or `deinit self` takes the
   value itself, with no copy (`m_*_own`, `m_*_eat`, `t_var_self_chain`).
   Of two methods that differ only in their `self`, a temporary and `a^` take
   the one with `var self`, and a variable, a field, an element and a
   reference the other one, whatever that is. No temporary takes `mut self`, so
   beside it `ref self` is called on one. Of `self` and `ref self` all take
   `self` (`rc_*`, `t_overload_var`).
3. **A static method does not use its receiver.** In `E.make(5)` with a
   static `make`, the calls inside `E` run in step 1, and what they give
   dies at once, unused, before the arguments are evaluated (`m_*_make`,
   `n_static_temp_trace`, `q_ref_static`). A place there is no use of it:
   it may already be dead, moved or never initialized (`q_moved_static`,
   `q_uninit_static`), and a copy into a variable used only so is not
   made. A late getter is not called, though the calls inside its index
   are (`k_late_static`, `q_late_static_idx`, `q_late_field_static`). An
   element of a list is still located, so its index must be in range
   (`q_elem_static_oob`).
4. **Reading a part of a late subscript** and
5. **changing a part of one** have a page of their own, [LATE.md](LATE.md).
6. **A method named on its struct** is a function whose first parameter is
   `self`: `P.get(p)` is `p.get()`, with the same conventions, copies and
   order (`n_*`, `q_name_*`), and `self` missing is `arityMismatch`
   (`n_get_noarg`, `n_copy_noarg`). Its receiver is an ordinary argument,
   so `P.inc(P(3))` is `immutablePlace` (`n_inc_temp`). The implicit
   `copy` and the built-in types' methods work the same way (`n_copy`,
   `n_int_*`, `n_str_upper`). `P.get` with no call is a function value
   (`q_name_fn_value`); `p.get` is not one, `unsupportedBoundMethod`
   (`q_name_inst_value`).
7. **`__init__` and `__deinit__` by name.** `p.__init__(a)` does not change
   `p`. It is `P(a)`, a new value, with `p` as the receiver of a static
   method (rule 3), and so is `P.__init__(a)`; `Int` and `Bool` included
   (`x_init*`, `x_int_*`, `x_bool_*`, `q_init_*`). A receiver that a call
   gives is found first, and dies before the arguments run (`q_init_order`,
   `in_arg2`, `in_two`). One that a getter gives is read by it, unless its
   struct has a setter too (`in_get`, `in_gset`). Arguments that fit no
   initializer are `noMatchingMethod` on a value and `noMatchingInit` on
   the type (`x_init_arity`, `x_init_type_arity`). A receiver `x^`, here and of a static method, reads `x` at the
   start and moves nothing: `x` must have a value and be one that may be moved, and when
   this is its last use it dies before the arguments run (`mt_*`). `p.__deinit__()` is a
   call of a `deinit self` method, for a struct that declares none too: `p`
   is copied unless this is its last use, and the destructor runs
   (`x_deinit*`, `q_deinit_*`).
8. **`out` parameters.** The `out` parameter of `__init__` may have any
   name, and stands for `self`: only that name is known in the body
   (`o_name_init*`, `on_name_*`), so another parameter or a variable may be
   called `self` (`on_name_param_self`, `on_name_var_self`). The `deinit`
   parameter of a destructor may have any name too (`on_del_name*`). It may be written with its type, which must be the
   struct's (`o_self_typed`, `o_init_wrong_type`), and anywhere in the
   list (`o_init_last`, `on_last*`), where neither positions nor the markers
   `/` and `*` count it (`on_after_slash*`), in a trait too (`on_trait_*`). In any
   other function, `out r: X` is the result, of
   type `X`, or `None` when no type is written (`o_result*`, `on_res_*`). It must have
   a value at the end, or `uninitializedUse`; `return` alone gives it back
   and `return e` works too. Such a method cannot also have `->`, an error
   with no class yet (`o_result_and_arrow`). An `out self` outside an
   initializer is `invalidSelf` (`o_out_self*`).
9. **Errors.** A member that the value's type lacks is `unknownAttribute`,
   and it is reported before anything about the arguments, but after an
   error inside the receiver (`e_nofield`, `e_member_before_arg`,
   `e_order_member_arg`). `None` has no members (`e_none_*`). Calling a
   field that is not a function is `missingMethod` (`e_field_called`). On
   a temporary, a `mut self` method reports an unknown name in its
   arguments or a wrong number of them first, then `immutablePlace`, then
   an argument of the wrong type (`e_mut_*`), and a store reports
   `immutablePlace` before any error in its value (`e_store_unknown`). A
   field named on the struct, `P.x`, is `unknownVariable`
   (`n_field`, `q_name_store`).
10. **Slices.** `p[a:b]` calls the getter of `p` that takes a `Slice` or a
    `ContiguousSlice`, on a value too (`c_struct*`, `s_list_slice`,
    `c_list_temp`). A slice of an array literal's `Array` works when it
    has no step, else `noMatchingMethod` (`c_array*`). A slice of a value
    whose getter takes only an `Int` is an error with no class yet (`c_int`,
    `c_struct_int`), and of one with no getter `notAList`
    (`c_struct_none`).
11. **A `range` is a struct like any other** where a member or a subscript is taken from it, in
    the header of a `for` too: `range(2, 10).start`, `range(10)[2]`. Which fields it has
    depends on how many arguments it was given, so `range(10).start` is `unknownAttribute`
    (`q_v`, `q_w`). Its subscript takes one integer. A slice, a text or a list there is
    `typeMismatch`, and the names in it are looked up first (`q_e`, `q_i`, `q_l`).

## Tested by prediction

A generator wrote random functions of 6 to 8 statements over a struct that
prints its copies and death, a struct of two of them, functions, methods
and references that nest up to three deep, and two structs with late
subscripts. A predictor applied rules 1 to 5 and the settled ones to give
every printed line. Its misses taught rule 3's copies that are not made,
the rereading of the index and the order of `v` in rule 5, and a
refinement of the transfers rule: a field that is replaced later moves out
at its last use before that ([transfers](../transfers/README.md), rule 3).
With these in the rule, the 1,000 functions of the earlier runs agree, and
so do 320 new ones, written after the last change to the predictor.
`r_mix_*` and `r_late_*` are the first five programs of each kind of the
new ones, eight functions each.

## Probes

Most probes share their declarations: `NAME.cases.json` lists the body of
`main` of each, and `NAME.template` the rest. `T` prints when it is made,
copied (a copy adds 100 to its number) and destroyed; `H` holds two of
them and an `Int`. `mk`, `mkh`, `ml`, `mr` make a `T`, an `H`, a list and a
struct with a subscript. `rd`, `va`, `mu`, `rf` take a read, `var`, `mut`
and `ref` parameter.

- `f_TY_DEST`: `mkh(1).t` given to each destination: `rd`, `mu`, `va`,
  `rf`, `vb` a `var`, `rb` a `ref`, `as` an assignment, `li` a list
  literal, `fw` a `@fieldwise_init`, `ret` a `return`, `di` `_ =`, `st` a
  statement. `T` at the end adds `^`. `TY` is `T`, `M` (`Movable`), `C`
  (`Copyable`), `Q` (register-passable), `I` (one `Int`), `TW` and `MW`
  (`H` has a destructor of its own).
- `b_BASE_USE`: other values and places instead of `mkh(1)`;
  `m_BASE_METHOD`: each kind of method, a field read and stores on each
  kind of receiver.
- `d_*`, `t_*`, `q_*`: temporaries in statements, conditions, loops,
  `try`, returns and references, and other mixes; `e_*`: errors.
- `s_*`: lists, `Int`, `String` and literals as the value; `r_*`: a
  subscript of a value.
- `q_a` to `q_ac`: members and subscripts of a `range`;
- `in_*`: `__init__` by name on every kind of receiver, with overloads and names;
- `n_*`: members named on the struct; `x_*`: `__init__` and `__deinit__`
  by name; `o_*`, `on_*`: `out` parameters; `l_*`: `len` of a struct; `c_*`:
  slices.
- `iNNN*`: the programs of the folded issues.

The probes of points 4 and 5, `k_*`, `p_*` but for `p_noget*`, `w_*`,
`*_late_*` and `i198_*`, are in [struct-subscripts](../struct-subscripts/README.md).

## Status

Steps 1 to 3 of the loop are done: every probe is recorded, at both of the
suite's compiler settings, and the rule explains each result.

Step 4 has modelled rules 1 to 3: a call's value is held in a hidden
temporary whose members are places, which cannot be changed where it is
made, which a `var self` or `deinit self` takes with no copy, and which dies
whole after the last use of any part. It has modelled rule 4 too: a part of
a late subscript is a part of the temporary that its getter gives, called
when the operation reads its operands. And it has modelled rule 5: a change
of such a part is written as the three statements that the rule gives, with
hidden variables. The model now agrees with 784 of the
795 probes here, and with 1,723 of the 1,733 in struct-subscripts. The others are
in the `behind.json` of their folder. A `for ref` loop over a member of a value
stays outside the subset. `^` on such a member and `P.__init__` and `P.copy`
follow the rules of [value-transfers](../value-transfers/README.md) and
[named-operators](../named-operators/README.md). An argument given by the
name `self` to an initializer whose new value has another name does not bind
(`on_name_param_self_kw`), and an array has no `x^.__init__()` (`mt_kind_array`). The rest wait on static methods called on a value,
initializers that a trait requires,
slices of values other than lists, and a few forms of other features.

## Folded issues

- #198, Treat a subscript of a struct as a place with a getter and a setter, as the compiler does: [struct-subscripts](../struct-subscripts/README.md)
- #206, Read a field or method of a value that is not a place: `d_*`, `m_*`, `s_int_*`
- #230, Accept len of a struct that conforms to Sized, as the compiler does: `i230`, `l_len*`
- #639, Follow the compiler on an out method whose self is declared with a type: `o_copyinit_old`, `o_out_self_typed*`
- #859, Resolve a method by how its call is written: a subscript's setter, an operator method by name: `i859`
- #1227, Accept an initializer's out receiver under a name other than self: `i1227`
- #1230, Use an out parameter's declared result type in methods, defaulting to None: `i1230`
- #1249, Model the implicit members of a struct used on its name, such as P.copy(p): `n_copy*`, `n_trivial`
- #1284, Model explicit __init__ and __deinit__ calls on a struct: `x_init*`, `x_deinit*`
- #1289, Model slices of an Array, an Int, a String and a struct with a getter: `c_*`
- #1459, Call __init__ on Int and Bool values by name: `x_int_*`, `x_bool_*`
