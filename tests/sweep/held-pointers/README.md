# Pointers in tuples and optional values

A part of the feature *pointers and origins* (#1822), whose README is in
[pointers](../pointers/README.md). A tuple, a `Tuple[…]`, an `Optional[…]` or a list of them may
hold a pointer, a view, or a struct with an origin parameter.

## Rule

1. **The type names the origin.** `(Pointer(to=a), 3)` has the type
   `Tuple[Pointer[Int, origin_of(a)], Int]`. Such a value behaves as one of a struct that is written with an
   origin parameter for each origin in it:

   ```mojo
   struct Tuple2[o: Origin]:
       var first: Pointer[Int, Self.o]
       var second: Int
   ```

   So `a` lives until the last use of any part of the value (`t_use_*`, `o_use_*`, `d_*`). A move of
   `a`, or a change of the list under a view, ends the value: each later use of it is an error, also
   that of the part that holds no pointer (`t_in1_*`).
2. **An element takes its origin with it**: `var p, n = t`, `t[0]`, `o.value()`, `o.take()` and
   `o.or_else(q)` give a pointer to the same places (`t_unp_*`, `t_uni_*`, `o_tk_*`, `o_tai_*`,
   `o_els_*`).
3. **Values with other origins are of another type.** `t = (Pointer(to=b), 4)` is an error where
   `t` holds a pointer to `a` (`t_asg_*`, `o_oth_*`). `None` fits every one.
   - The elements of a list keep their type in `enumerate`, `zip`, `reversed` and a `Span`, and so do both
     arguments of `swap`, which must have one type. A struct whose pointer may change `a` cannot be in
     `swap` with another such one, which is `argumentExclusivity` (`lp_*`), also when a method gives the place, as in
     `swap(z.value(), x)` (`lq_swap_*`).
   - An `Optional` of structs whose pointers may change something gives such a struct back (`lq_optional_*`).
4. **In a signature** the origin stands where it does in the type of a pointer: `_`, an origin
   parameter or `origin_of(x)` (`f_*`).
   - **The type of a part** follows the rules of any type. A struct with a parameter `[o: MutOrigin]` takes only an origin
     that may be changed ([origins](../origins/README.md), point 17), so `K[o]` for an `[o: Origin]` or an
     `[o: ImmOrigin]` is `typeMismatch`, also in a tuple, an `Optional`, a list or a dictionary. That holds for a
     signature, a field, a variable and a call, and the error comes before one in the value given (`mo_*`).
     A generic struct that holds such a value is no different: `Case[K[o]]` is fine for a `[o: MutOrigin]` and
     `typeMismatch` for another one, and inside `struct Case[T]` the field `var item: Self.T` is fine (`mg_*`).
     The name of the origin parameter says nothing: one that a program calls `src_origin0`, `T_origin0` beside a type
     parameter `T`, or `held0` is judged like any other (`mn_*`).
   - **The variable that the origin names** is the innermost one of that name where the type stands, also inside an
     `Optional` or a tuple: the variable of a loop, `Optional[Pointer[Int, origin_of(x)]]` in `for ref x in xs`, or one that
     hides another `x` (`lv_*`). A pointer to the other `x` is then `typeMismatch` (`lv_shadow_outer`).
5. **The traits** come from the parts (`r_*`, `c_*`). A tuple has `Copyable`, `ImplicitlyCopyable`,
   `Writable`, `Equatable`, `Comparable`, `Hashable`, `Defaultable`, `RegisterPassable` and
   `TrivialRegisterPassable` if each element has it, and always `Sized`. An `Optional` has the
   first four and `Hashable` and `RegisterPassable` if its value has them, and always `Boolable`,
   `Defaultable` and `Iterable`.
6. **A call that is given a pointer that may change ends the references to elements** (`k_*`,
   `q_*`). Let `t` have a type that names a pointer that may change the list `a`. Any call that is
   given `t`, as an argument or as the receiver, and by any convention, `read` among them, ends
   each reference, pointer and view into the elements of `a`:

   ```mojo
   var t = (Pointer(to=a), 3)
   ref x = a[0]
   print(t[1])    # t[1] is a call that is given t
   print(x)       # error: use of invalidated interior reference 'a["element"]'
   ```

   - **What counts** is the type of the value, not what the call does with it. A pointer that only reads
     does not count, one of a parameter whose origin is `_` does. A call that gives such a value
     does not count for its result: `Pointer(to=a)` ends nothing, `Pointer(to=t)` does.
   - **What ends** is each reference, pointer and view into an element of `a`, at any depth, or into
     the bytes of a text. A reference to `a` itself or to a field that is in no list stays valid. When
     the pointer leads to `a[0]`, the references into `a[0]` end, those to `a[0]` do not.
   - **Written with no call.** `len(t)`, `t[1]`, `t.copy()`, `o is None`, `if xs`, `x in t`, the making of a
     tuple, an optional value, a list or a struct from the pointer, `print(p)` and a loop over a list of
     pointers are calls. So is the conversion to a pointer that only reads, `as_imm()` or implicit.
   - **Operations that only look at the pointer** end nothing: `p[]`, `p[i]`, the comparisons, `unsafe_offset`,
     `unsafe_bitcast` and `unsafe_origin_cast`. So do `append` and `insert` of a list of pointers, the field
     `length` of an array, and `t.__len__()` of a tuple, though `len(t)` is a call.
   - What a pointer leads to may hold a pointer to `a`. That one counts for these operations too: `q[]` ends
     the references when `q` points to `t` (`n8_*`).
   - **Implicit copies** (`n6_*`, `n7_*`). A copy that copies the bits is no call: one of a pointer,
     and of a struct with no copy initializer whose fields are all such. A type that is
     `RegisterPassable` but not `TrivialRegisterPassable` is copied by a call all the same. A tuple or an
     `Optional` is `RegisterPassable` when its parts are. So the copy of `(Pointer(to=a), 1)` is a
     call, and that of a struct with these two fields is none. At the last use of a variable, a struct that is
     not `RegisterPassable` and whose copy copies the bits is still copied, and the variable is destroyed (`bits_*`).
   - **Moves.** `t^` into a variable is a call unless the type is `RegisterPassable`. For a `var` parameter
     there is only the call itself.
   - **Views.** A `Span` that may change its elements counts when these hold a list: `len(s)`, `s.copy()`, a loop over
     the variable `s` or `f(s)` ends the references into `xs[0]`, for a list `xs` of lists.
     `s[i]`, a slice, `if s`, `s.__len__()`, `s == s2`, `unsafe_ptr()` and a loop over `Span(xs)` do not.
   - **Order in one call.** First all arguments are located. Then copies for `var` parameters and
     conversions are made, and then the call is made. So `f(a[0], t)` is fine for a parameter `Int`, but an error
     when `t` is a tuple for a `var` parameter. `print(a[0], t[1])` is an error, since `t[1]`
     is called after `a[0]` is located, and `print(t[1], a[0])` is none. `a[t[1]] = 5` is fine, since the
     element is located after its index.
7. **Hashes** (`hv_*`). A view of a list gives a hasher the number of its elements as an `Int`, then the elements. So
   `hash(Span(xs)) == hash((2, 1, 2))` for `xs = [1, 2]`, and the hash of the list is another one. A view of a
   text has the hash of the text. Tuples and `Optional`s take in the hash of a view as that of any
   value. The origins in a type do not matter for a hash, and pointers have none.
8. **`RegisterPassable`** (`rp_*`). `Optional[T]` has it exactly when `T` does, also as a field and as an
   argument for a type parameter. It never has `TrivialRegisterPassable`.
9. **Lists and arrays of pointers** (`cq_*`, `cm_*`). They compare by the addresses. An array has all six comparisons, a
   list only `==` and `!=`. By rule 6 the pointers count for the exclusivity of arguments too. Let `xs` be a list of pointers that
   may change `a`. Then `xs == xs`, `p in xs`, `xs.count(p)`, `xs.extend(ys)` and `f(xs, xs)` are errors
   (`argumentExclusivity`), and `xs.append(p)`, `xs.insert(0, p)`, `xs[0] = p` and `xs[0] == p` are fine.
10. **A value that holds a pointer moves at its last use** as any other does (`gl_*`), but for one that is
    copied bit by bit (`bits_*`). When a call or a list takes `v` for the last time, the value moves there and
    dies there. What it points to lives until the call is done, since the call may read it: `var s = v.into()`
    prints `del` for `v` and then for the variable under it. When another argument uses `v` too, the call gets a copy
    (`gl_add_self`). A `v` that nothing uses dies before what it points to (`gl_unused`).
    - **When a call that may raise gives the value** and nothing uses it, its destructor runs first, and then what its
      pointers lead to dies. The other temporary values of the call die before (`rz_*`).
    - **An owned argument is the exception.** When nothing uses a value that points to `var a`, or to a field of a
      `deinit self`, the compiler destroys `a` first, and the destructor of the value then reads what is gone
      (`oa_*`). This holds whether or not a call may raise. A local variable, a borrowed argument and an owned one
      that something uses later live long enough. It is a compiler bug
      ([record](../../../docs/conformance/compiler-bugs/issue-2506-owned-argument-order.json)), which the human ruled on
      2026-12-30 and which gets a PR of its own. Until then the model runs the destructor first, as `main` does.
11. **A pointer to a value that holds a pointer** has the origins of both in its type (`np_*`). A change
    of the inner variable ends only what reads through the inner pointer.
12. **Dictionaries of pointers** (`nl_*`). Of the methods of a `Dict`, `d[k] = p` and `d.setdefault(k, p)` may be given
    a pointer to what the values may change already. `d.get(k, p)`, `d.pop(k, p)`, `d.update(e)` and `d | e` are
    `argumentExclusivity`. By rule 6 all of them end the references into `xs[0]` when the values point to `xs`, and so do
    `len(d)`, `k in d` and `d.clear()`.

## Probes

- `t_FORM_KIND`, `o_FORM_KIND`: tuples and optional values. `KIND` is `p` a pointer, `i` one that
  only reads, `e` one to an element, `s` a `Span`, `l` one of a list of texts, `t` a `StringSpan`, and `v` a struct
  with a pointer.
- `f_`: functions, structs and other forms. `d_`: when the values die.
- `r_TRAIT_*`, `c_TRAIT_*`: traits. In `c_`, the two last letters are the container's parts.
- `k_FORM_USE`: rule 6. `FORM` is what holds the pointer and how it is used, and `USE` where the reference
  to `a[0]` stands: `ref` a variable, `arg` and `rev` the same `print`, `own` a copy, `bin` a sum.
- `q_`: the other operations of rule 6. `gl_`: rule 10. `np_`: rule 11. `nl_`: rule 12.
- `nN_`: what counts as a call in rule 6. `n1` who is given the pointer and what ends, `n2` the
  operations of pointers, tuples and optional values, `n3` arguments, lists of pointers and conditions, `n4` views,
  `n5` assignments and closures, `n6` and `n7` copies and moves, `n8` pointers to pointers, `n9` loops
  over views and indices of what is assigned.
- `hv_`, `rp_`, `cq_`, `cm_`: rules 7 to 9.
- `lp_FORM_KIND`: a struct with an origin parameter in loops and `swap`. `KIND` is `triv` one that copies bit by bit,
  `copy` one with a copy initializer, `typ` one with a type parameter too, and `mut` one with a `MutOrigin`.
- `lq_`: more of these, with lists that a parameter gives, `zip` in `enumerate`, places that a method gives and `Optional`.
- `oa_`: a value that points to an owned argument, and what is like it.
- `mo_FORM_USE`: a struct with a `MutOrigin` in a type that the program writes (rule 4). `USE` is `mut` with an origin that may
  be changed, `any` and `imm` with another one, and otherwise the place of the type. `mo_i_` are single cases.
- `mg_`: a struct with a `MutOrigin` in a generic struct of the program or as the argument of a generic function.
- `mn_FORM_USE`: origin parameters of the program with names like `T_origin0` and `held0`, in the places of `mo_`.
- `lv_`: types that name the variable of a loop, or one that hides another (rule 4). `al_`: a `comptime` name with an origin
  parameter, and two origins in one `Optional`.
- `rz_`: a value that a call which may raise gives, in statements that use it and that do not.
- `bits_`: the last use of a struct with a destructor whose field is a pointer, a view or another value
  that is copied bit by bit; `bits_tups` holds a `String` and moves.

## Status

Steps 1 to 3 of the loop are done, and the model has rules 1 to 12. It agrees on 1,639 of the 1,707
probes. The other 68 are in `behind.json`, each under the issue that it waits for:

- an array of views compared with itself (`cq_spaneq`, #2501), and the hash of a struct with an origin parameter
  (`hv_field`, #2501);
- a dictionary literal whose pointers lead to two variables, a pointer in a `Deque` (`nl_d_two_vars`, `nl_dq_append`,
  #2501), `d[k] = []` and `d[k] = None` in a dictionary whose values hold pointers (`nl_d_list_append`, `nl_d_opt`,
  #2501), and `ImmOrigin(o)` in the type of a dictionary's values (`nl_d_update_imm`, #2501);
- calls that end a reference through a view of lists, such as `Bool(s)`, `s.copy()` and a loop over `reversed` or
  `enumerate` of one, and `s.as_imm()`, which ends none (`n4_s_*`, `n9_*`, #2501);
- `None` as the argument of a struct's initializer for a field that holds an optional pointer (`f_son`, #2501), and a
  pointer to the variable of a comprehension (`f_enu`, #2501);
- a loop over `enumerate` of a list that a parameter gives, whose elements hold pointers, and over `enumerate` of a `zip` of
  two such lists (`lq_param_*`, `lq_zip_two`, `lq_zip_same`, `lq_zip_tuple`, #2501). A variable's list is fine there, and so is
  a loop over the parameter itself, `zip` or `reversed`;
- the destructor of a value that points to an owned argument and that nothing uses (`oa_*`, #2501), rule 10;
- a program's own generic struct around one with an origin, `Keep[K[o]]` (`mo_keep_*`), a dictionary literal of structs with
  origins as an argument (`mo_dict_mut`), the origin of a parameter's type, `K[z.o]` for `z: K[_]` (`mo_i_open_local`), and
  `origin_of(a)` for an `a: Int` that has no place in memory (`mo_i_local_reads`), all #2501;
- in a generic struct too, `K[_]` in `z: Case[K[_]]` (`mg_open`), and `z: Tag[K[o]]` where no other parameter names `o` or no field
  of `Tag` has the type (`mg_unheld_parameter`). `Case[K[o]]` is accepted for a function's own `[o: ImmOrigin]`, for
  the `[o: Origin]` of a `MutPointer[Int, o]`, which is an error by itself, and as `Case[K[origin_of(x)]]` for a
  `ref x: Int` (`mg_local_imm`, `mg_mut_pointer_of_any`, `mg_ref_result`). A call never
  fits an `ImmPointer[Int, o]` with an `[o: MutOrigin]`, and the model has another error for it (`mg_imm_pointer_of_mut*`).
  And a generic function that gives a tuple of two copies of `v: T` has `argumentExclusivity` when `T` holds a
  pointer that may change something (`mg_tuple_result`), all #2501;
- `Pointer(to=x)` where a `Pointer[Int, origin_of(x)]` is written, for the `x` of `for x in range(3)` or of a loop over a
  new list, and for an argument `x: Int` that has no place in memory: the compiler rejects these (`lv_range_*`,
  `lv_owned_list_plain`, `lv_argument_read`, #2501), also with no `Optional` around the type;
- a `comptime` name with an origin parameter, `ref [MutAnyOrigin] n` and `ImmOrigin(origin_of(a))` in the brackets of
  `Pointer[_, …]` (`al_*`, #2501);
- a pointer that a closure copies from the scope around it (`n3_cl_cp`, #2501);
- a conversion to `ImmPointer`, conditionals of pointers, and generic functions that give a struct with origins back
  (`n2_o_*`, `n1_idv`, #2501);
- another class of error, as for a pointer compared with itself, where the compiler names the two
  arguments (`argumentExclusivity`) and the model the reference that ended (`n8_eq`, #2501).
