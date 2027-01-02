# Feature: pointers and origins

A feature of the rule loop (#1822)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
type `Pointer[T, origin]`, what may be done through it, and how long its
target lives. Three folders beside this one hold the rest of the feature:
[origins](../origins/README.md), the types that a pointer may have and
convert to, and explicit origins in signatures; and
[allocations](../allocations/README.md), pointers made from an address,
`alloc`, `OwnedPointer` and `ArcPointer`. A third,
[type-arguments](../type-arguments/README.md), has pointers and views for type parameters. It combines with settled rules: the
steps of an operation ([operand-order](../operand-order/README.md), #1582),
copies and moves ([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592), and slices that give a view
([views](../views/README.md), #1225).

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that `Pointer(to=place)` is a `ref` binding that can also be
kept as a value. The 149 `pl_*` programs were each run twice, with
`ref r = PLACE` and with `var r = Pointer(to=PLACE)` and `r[]` for `r`: 139
pairs agree, one differs only in the column of a message, and nine show the
four differences of rule 2.

1. **A pointer is a `ref` in a value.** `Pointer(to=place)` has the origin of
   the place, and `p[]` is a place: it is read, assigned, changed with `+=`,
   passed `mut`, bound with `ref`, copied from, and its fields and elements
   are places too (`va_basic`, `pl_*`). It cannot be moved out:
   `transferFromElement`. Everything below about when the target is valid,
   alive or aliased is the settled rule of a `ref` with that origin.
2. **Where it differs from a `ref`.**
   - `Pointer(to=5)` and `Pointer(to=num(3))` work, where `ref` is
     `escapingReference` (`pl_literal`, `pl_call_ret_val`).
   - A pointer to a temporary, a literal or the variable of a plain
     `for i in range(n)` only reads its target: a change is
     `immutablePlace` (`pl_call_ret_T`, `pl_for_range_mut`, `tmp_*`), and
     passing it where a pointer that can change its target is wanted is
     `typeMismatch` (`rng5`, `tmp_mutarg`). With `for var i` it can change it (`rng3`), and so it can
     through a temporary `ArcPointer` (`tmp_arc`).
     A function may return a pointer to a temporary that it is passed. The
     temporary lives until the last use of the pointer, as a variable would, and
     through a `ref` parameter it can only be read (`mo_ret_temp*`).
     So does the value that a subscript's getter gives, `Pointer(to=h[4])` or
     `f(h[4].w)`; a getter that gives a reference points into `h`. When the
     struct has a setter too, the getter runs once all arguments are evaluated
     (`gv_*`).
   - The element that a loop over a list gives has the origin of the list, not
     that of an element as `xs[0]` has, with `for ref` too. So it stays valid
     when the list grows, and `origin_of(xs)` takes the pointer in a `for ref`
     loop, while `origin_of(xs[0])` does not (`mo_lp_*`).
   - Making a pointer uses its target, so the target must be initialized,
     and whole: otherwise `uninitializedUse` (`pl_uninit_target*`,
     `pl_init_self_whole`), or `partiallyDestroyed` after a field was moved
     out (`pl_moved_field_use`).
3. **A pointer is a small value.** It copies implicitly, copies no target,
   and has no destructor; `p^` leaves `p` usable (`va_cp*`).
   - `p = q` makes `p` point elsewhere, and writes nothing to the target.
     The type of `q` must convert to the type of `p`, by the rule of
     [origins](../origins/README.md): `p = Pointer(to=b)` after
     `var p = Pointer(to=a)` is `typeMismatch` (`va_re_*`).
   - `p == q` and `<` compare addresses (`va_eq`, `va_lt`); `Int(p)` is the
     address. There is no `is`, no `==` with `None`, and `p.n` does not reach
     into the target (`va_is`, `va_eq_none`, `va_elem_field`).
   - `p.unsafe_offset(i)[]`, `p[unsafe_offset=i]`, `p[i]` and `(p + i)[]` are
     the element `i` places further; `i` may be any integer type
     (`ad_offset_idx`, `ad_plain_idx`, `ad_plus`), and a `UInt64` above the
     largest `Int` counts back (`off_u64_big`). A float or a vector is
     `violatedConstraint`, once the function is built (`off_o_f`, `off_o_vec`). A
     `Bool` or a `String` fits no `unsafe_offset`, `noMatchingMethod`, and a `Bool`
     no `+`, `typeMismatch` (`off_o_bool`, `off_p_bool`). The offset has no keyword
     (`off_kw`). `q - p` is the distance.
     There is no `p - 1`, which is `typeMismatch` (`mo_minus`), and no `+=`
     (`ad_iadd`).
   - Where a pointer is expected, braces with names call its type with these
     arguments: `{to = x}`, `{unsafe_from_address = n}` (`br_*`). The same
     holds for any type, as in `{b = 2, a = 1}` for a struct.
   - A pointer to a pointer, and pointers in a list, a tuple, an `Optional`
     or a struct, follow the same rule, with the origins in the type of the
     container (`lt_21` to `lt_27`, `si_struct_keep`, `lj_struct`).
4. **What keeps a target alive.** A use of a pointer is a use of every value
   in its origin (`lt_*`). For `Pointer(to=a) if c else Pointer(to=b)`, or a
   pointer declared with `origin_of(a, b)`, that is both, whichever it points
   to. In detail:
   - Making a pointer uses the target only. A pointer that is never used
     again dies where it was made or assigned, and *that* uses its whole
     declared origin (`lt_w_*`, `lt_asg_*`).
   - `p[]` as a borrowed argument, a store or a change of the target uses
     the origin until the operation is done; `p[].n` read as a number,
     `p == q`, and a copy of `p` use it when they are read, in the order of
     the operands (`lt_17`, `lt_42`).
   - Values whose last use is the same step die in the settled order: the
     last declared first.
5. **Stores.** `p[] = T(2)` destroys the old target first and then makes the
   new value (`lt_3`). A number that the new value takes from the target is
   read before that (`lt_16`).
   - `p[] = q[]` copies (`lt_10` to `lt_14`). When the origins of `p` and `q` may overlap, the copy
     is made first, then what only `q` refers to dies if this is its last
     use, then the old target. When they do not, the old target dies, the
     copy is made, and the owners die last. `b = p[]` for a variable `b` is
     the same, and makes no copy when nothing uses `b` later, unless `b` is
     in the origin of `p`.
   - `p[] = a`, for a variable `a` at its last use, moves.
   - An assignment to the *variable*, `a = T(2)`, is not a use of its old
     value, which dies after its own last use, while `p` stays valid and sees
     the new value (`lt_1`, `lt_4`, `lt_5`).
6. **When a pointer stops being valid.** As for a `ref`: a change of a list
   makes the pointers to its elements invalid, `xs.unsafe_ptr()` included,
   and the assignment of a variable, a field or an array does not.
   - What a call changes does not make the pointer that it returns invalid:
     `s.at(0)[]` is accepted when `at` takes `mut self` and points into a list
     of `self`. It does make an earlier one invalid, as in
     `two(s.at(0)[], s.at(1)[])`, or in
     `f(Pointer(to=xs[0]), grow(xs))` (`im_*`).
   - A pointer to the value of a dictionary, `d[k]`, ends when `d[j] = v`, `pop`, `clear`, `update`
     or `setdefault` changes the dictionary, whichever key they name, and at a loop over it, over its
     `keys()`, `values()` or `items()`. It stays at `d[j] += v`, `len(d)`, `d.get(k)`,
     `k in d` and `d == d` (`dv_*`).
   - The start of a loop over a dictionary or a deque is a call that is given a pointer to all of it. It ends pointers into the
     dictionary only where that can change: not for a `read` parameter or through a pointer that only reads. The
     variable of a loop has the origin of the dictionary, `d`, not of its values. So neither another loop over `d` nor
     a change of `d` ends it, and nested loops run, but both end `ref r = d[k]` and `ref r = x[0]` for
     a loop variable `x` that is a list. A pointer to `x` has the origin `d` too, and it reads only, unless the
     loop has `ref x` (`tg_lp_*`). A change through `x` is one of `d` and ends `ref r = d[k]` (`dl_*`, `vl_*`).
   - Any use of an invalid pointer is `invalidatedReference`, also one that
     does not touch the target: a copy, `==`, `Int(p)`, `_ = p`,
     `p.unsafe_offset(1)`, `p.as_imm()` (`lt_45` to `lt_53`).
   - An assignment makes `p` valid again, not its copies
     (`va_re_elem_inval*`).
   - Once the target was moved away, a use that reads or writes it, passes
     the pointer to a call, or takes `Int(p)`, is `uninitializedUse`; `p.copy()`, `p.as_imm()`,
     `[p]`, `(p, 1)` and `Pointer(to=p)` are such calls. `var q = p`,
     `==`, `<`, `_ = p`, `ref r = p[]`, `p.unsafe_offset(0)`, `p.unsafe_bitcast[T]()` and
     `p.unsafe_origin_cast[o]()` are `partiallyDestroyed`. For a pointer into a list that was moved, all are
     `uninitializedUse` (`mv_*`). A new value in the variable ends this
     (`lt_6`).
7. **Aliasing in one call.** A pointer argument is an access of its origin: a
   changing one when the parameter's type lets it change the target, or its
   type does not say, even if the callee never does; a reading one for
   `Pointer[mut=False, T, _]`, `ImmPointer[T, _]`, or after `.as_imm()`. Two
   accesses that may overlap, one of them changing, are
   `argumentExclusivity` (`va_arg_*`, `ex_*`). So `f(p, p)`, `print(p, p)`,
   `(p, p)`, `f(p, t)` with `p` a pointer to `t`, and pointers to two elements
   of one list or array are rejected; pointers to two fields are not.
   - `[Pointer(to=a), Pointer(to=b)]` is rejected as well: both elements get
     the origin of both (`lt_24`, `lt_28`).
   - A number read before the call, `p[].n` or an `Int` parameter, is no
     access, nor is `==` (`ex_twoderef`, `ex_deref_and_ptr_num`, `ex_varg`).
   - A pointer with no tracked origin conflicts with nothing (`ad_two*`,
     `ex_meth_unt`). In `self.n = p[] + 1` with such a `p` to `self.n`, the number is still there
     when `p[]` is read, though nothing else uses it before it is replaced (`ut_mf`, `ut_t`, `ut_r`).
8. **Order.** `p[]` is read late, as a place is: `two(p[], g(p))` prints the
   value that `g` stored (`ex_call_in_arg`). In `g(p)[] = num(2)` the call
   that gives the pointer runs first, then the value (`ex_ord`), and
   `p[unsafe_offset=i()] = v()` runs `i` before `v` (`ex_ord_idx`, `of_*`).
9. **Two errors.** Types and mutability are checked in the order of the text,
   then uninitialized and invalid values over the whole body
   (`ms_two_errs*`).

10. **A pointer that chooses a function.** Among several functions of one
    name, a call takes the one with the fewest conversions, and then the one
    with the fewest parameters left open, as for every other argument.
    - `Pointer[T, _]` and `[o: Origin]` take any pointer with no conversion and
      leave two parameters open: the origin, and whether the target may change
      (`ov_P_M_mut`, `ov_O_OM_imm`).
    - `MutPointer[T, _]` and `[o: MutOrigin]` take a pointer that may change its
      target, and leave one open (`ov_M_U_imm`, `ov_M_U_unt`).
    - `ImmPointer[T, _]` leaves one open too. A pointer that may change its
      target is one conversion away (`ov_P_I_mut`, `ov_P_I_imm`, `ov_M_I_mut`).
    - A type with a named origin leaves none open. It takes a pointer of that
      very type with no conversion, and one that converts to it with one
      (`ov_I_A_mut`, `ov_U_A_unt`, `ov_A_V_unt`). One conversion widens the
      origin or gives up changing, not both (`ov_U_B_mut`).
    - `_` and an origin parameter of the same kind are one signature: the second
      function is a redefinition (`ov_P_O_mut`, `ov_M_OM_mut`).
    - A static method may stand beside others of its name, also beside a method
      with a receiver (`ov_static`, `ov_static_mixed`).
11. **A pointer from a pointer with no tracked origin** (`ut_*`). `Pointer(to=p[])` has the origin of `p`, also for
    a field or an element of `p[]`, and through `ref r = p[]`.
12. **The text of a pointer** (`tx_*`) is its address, as `hex` writes it, in `print`, `String`, a t-string, `format`,
    a list and an optional value. `repr(p)` is
    `Pointer[mut=True, SIMD[DType.int, 1], address_space=AddressSpace.generic](0x10)` for a pointer to an `Int`.
13. **The storage of a list** (`sp_*`, `nu_*`). `xs._storage_ptr()` points to the first element, with the origin
    `xs`: a change of the list does not end it. `xs._unsafe_next_uninit_ptr()` points behind the last element, with
    the origin of the elements, as `xs.unsafe_ptr()`. No other type has the two, and a list, array or view that names
    one of the three without a call is `unsupportedBoundMethod`.

14. **Arguments by name** (`kn_*`). `unsafe_load(offset=…)`, `unsafe_store(offset=…, val=…)` in any order,
    `__add__(offset=…)` and `__sub__(rhs=…)` take names. The arguments of `unsafe_offset`, of `unsafe_write(value)` and of the
    comparisons have none: `noMatchingMethod`.
15. **`p.unsafe_write(copy=x)`** (`kn_copy_*`) reads `x` and changes the target of `p`. Where `p` may point to `x`, that is
    `argumentExclusivity`, also for `copy=p[]` and for another element of the same list. A pointer with no
    tracked origin or any origin names nothing, and a new value, as in `copy=x.copy()`, is no place.

## Not recorded

- `if p:` is rejected with a message that has no class yet: "Pointer is
  non-null by design, so Bool(ptr) is not meaningful".
- Programs that print an address, or read past the end of what a pointer
  points into. The second is undefined.
- **A likely compiler bug.** When nothing in a loop, or after it, uses a
  pointer except to give it a new value, as in
  `for _ in range(2): p = p.unsafe_offset(1)`, the target is destroyed before
  the loop, again at the end of each iteration, and again after it. The
  program frees memory twice. The record is
  [issue-1822-pointer-loop.json](../../../docs/conformance/compiler-bugs/issue-1822-pointer-loop.json).
  In the same way a loop that only copies or compares a pointer does not keep
  its target alive, although the same statement outside a loop does; that
  alone has no bad effect. When the target is read in the loop or after it,
  the rule holds (`lt_loop_*`).
- Programs that show the known bugs D-0018 and D-0022: a loop whose last use
  of a variable stores into one of its fields, or only reads a field's field.

## Tested by prediction

A script writes random functions of 6 to 11 statements over two variables, a
struct with two fields, a list, an `OwnedPointer`, a `read` and a `mut`
parameter, with pointers to them, to fields and to elements, unions,
declared origins, pointers from an address, copies, stores, moves, calls,
appends, branches and loops. It applies rules 1 to 7, the rule of
conversions and the settled ones to give every printed line or the class of
the first error.

- It was corrected several times, up to a round of 320 functions with one
  wrong. After the last correction it gave every line of 560 new functions,
  each run on both values of its condition.
- It gave the error of 192 new functions with an error: 96 of any kind, and 96
  with a use of an invalid or moved target.

The `r_*` probes are 150 functions of a later seed that are accepted, `rb_*`
are 45 with an error of any kind, and `rf_*` are 45 with a use of an invalid
or moved target. Rules 2, 8 and 9 rest on the hand-written probes. The
scripts are in the project files under `pointers/`.

## Probes

`NAME.cases.json` lists the body of each probe, and `NAME.template` the
declarations they share. `T` prints when it is made, copied (a copy adds 100
to its number) and destroyed; `C` needs an explicit copy and `M` can only
move.

- `va_`: the pointer as a value, its type and its operators.
- `pl_`: the programs that were compared with a `ref`.
- `lt_`: lifetimes and invalidation; `mv_`: after the target moved.
- `ex_`: aliasing and order; `tmp_`, `rng`: pointers to temporaries and loop
  variables.
- `r_`, `rb_`, `rf_`: random functions.
- `ov_`: two functions of one name and a pointer. The name `ov_P_I_mut` says
  which parameter each has, and what the pointer may do; `unt` is one with an
  untracked origin.
- `mo_`: written while the model was made, on what the others leave open:
  pointers to values of other types, a copy of a value onto itself through a
  pointer, and what a returned pointer to a temporary keeps alive.
- `ho_`: a field read through a pointer to a temporary, before an operand that
  is evaluated in a branch.
- `of_`: a write to `p[unsafe_offset=i]` whose value uses or changes `i`, beside
  the same writes through a function that gives its argument back.
- `im_`: the pointer that a call returns, used at once, when the call may change
  what it points into.
- `off_`: offsets of every type; `br_`: pointers made in braces.
- `gv_`: pointers to what a subscript's getter gives, `h[4]`; the ones that end
  in `_set` have a setter too.
- `dv_`: pointers and references to the values of dictionaries and other
  collections; `dl_`, `vl_`: beside loops over them; `mv_1` to `mv_16`: one use each after the target moved.
- `gp_`: vectors whose lanes lie apart in memory, `unsafe_strided_load`, `unsafe_gather` and the methods that store.
  The offsets are integers of any type (`gp_ga_u8`), of two lanes with one place the last one is stored
  (`gp_sc_dup`), and a lane that a mask leaves out is that of `default`, or 0 (`gp_ga_masko`).
- `tg_`: programs that use the storage of lists, loops over dictionaries, views and written origins together.
- `sp_`, `nu_`: the pointers to the storage of a list (#1219). `nu_raw`, `nu_cap` and `nu_mv` store a value in
  its spare room.
- `pc_`, `pd_`, `pe_`: closures that capture a pointer. The closure's type names the origin of what it refers to, so a call
  passes them. One origin counts once: `mut a` beside a pointer to `a` is accepted, and beside a pointer to `a[0]` it is
  not once the closure is called (`pe_mut_a_first` never calls it). An index into the captured list beside such a pointer has an error
  of its own (`pe_imm_el_list`).
  `pc_names*`: functions, a struct and a closure whose own parameters have names like those that a model could give to captured ones.
- `kn_`: arguments by name.
- `rp_`: `ref s = f()` where `f` gives a pointer with no tracked origin, which the model accepts (#2501).
- `sp_bytes_*`, `sp_numbers_*`: a `Span` over memory at another type than that of its values. The model has no
  such view yet (#2501).
- `given_`: a pointer that a function gives for its argument, in a comprehension, and the type of one as a constant, whose size is known after `x^` too. A constant
  type written with `origin_of(n)` is valid too, which the model misses (`given_constant_written`, #2501).
- `reference_to_pointer*`: a use of `ref r = p` needs what `p` leads to.
- `tx_`: the text of a pointer. `ut_`: pointers with no tracked origin.

## Status

Steps 1 to 3 of the loop are done: 1,086 probes in the three folders are
recorded at both of the suite's compiler settings, and the rule explains each
result.

Step 4, the model, is done for the pointers that `Pointer(to=p)`, `unsafe_ptr`
and an address make ([layout](../layout/README.md#status)). The
programs that it does not cover are in the folders' `behind.json`, each under the issue that it
waits for: which error a program has and other rare programs (#2501), when a value is destroyed,
closures that take a pointer by `var` (#2501), and others. Appendix A of the specification names them.
