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
4. **In a signature** the origin stands where it does in the type of a pointer: `_`, an origin
   parameter or `origin_of(x)` (`f_*`).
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

   - It is a call too when `len(t)`, `o is None`, `o.take()`, a method of a struct, `p.copy()`, a
     loop over a list of pointers, or the making of a tuple, an optional value, a list or a struct from the
     pointer is written.
   - It is none for `p[]`, `len(p[])`, `p == q`, a field `t.n` or `t.p[]`, an implicit copy or a move
     of a pointer, an implicit copy of a struct, and `Pointer(to=a)` itself.
   - A pointer from `as_imm()` ends nothing. Nor does a call end a reference to a variable
     or to a field that is no element of a list or a byte of a text.
   - In one call, `f(a[0], t)` is fine for a parameter `Int`. `print(a[0], t[1])` is an error, since `t[1]`
     is called after `a[0]` is located, and `print(t[1], a[0])` is none.
7. **A value that holds a pointer moves at its last use** as any other does (`gl_*`). When a call or a list takes `v`
   for the last time, the value moves there and dies there. What it points to lives until the call is done, since
   the call may read it: `var s = v.into()` prints `del` for `v` and then for the variable under it. When another argument
   uses `v` too, the call gets a copy (`gl_add_self`). A `v` that nothing uses dies before what it points to (`gl_unused`).
8. **A pointer to a value that holds a pointer** has the origins of both in its type (`np_*`). A change
   of the inner variable ends only what reads through the inner pointer.

## Probes

- `t_FORM_KIND`, `o_FORM_KIND`: tuples and optional values. `KIND` is `p` a pointer, `i` one that
  only reads, `e` one to an element, `s` a `Span`, `l` one of a list of texts, `t` a `StringSpan`, and `v` a struct
  with a pointer.
- `f_`: functions, structs and other forms. `d_`: when the values die.
- `r_TRAIT_*`, `c_TRAIT_*`: traits. In `c_`, the two last letters are the container's parts.
- `k_FORM_USE`: rule 6. `FORM` is what holds the pointer and how it is used, and `USE` where the reference
  to `a[0]` stands: `ref` a variable, `arg` and `rev` the same `print`, `own` a copy, `bin` a sum.
- `q_`: the other operations of rule 6. `gl_`: rule 7. `np_`: rule 8.

## Status

Steps 1 to 3 of the loop are done. The model has rules 1 to 5, and agrees on 623 of the 746
probes. The other 123 are in `behind.json` under #1822. Of these, 108 need rule 6, which the
model does not have yet. The others are the trait `Hashable` of values that hold a view, `Iterable` and
`RegisterPassable` of optional values, `None` as the argument of a struct's initializer for a field
that holds an optional pointer (`f_son`), and a pointer to the variable of a comprehension (`f_enu`).
