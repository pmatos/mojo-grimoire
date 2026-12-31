# Allocations: addresses, `alloc`, `OwnedPointer` and `ArcPointer`

A part of the feature *pointers and origins* (#1822), whose README is in
[pointers](../pointers/README.md). It holds what the rules there do not say:
pointers that the compiler does not track, memory that the program manages
itself, and the two owning pointers.

## Rule

1. **A pointer from an address.**
   `Pointer[T, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=t)))`
   points to `t`, and the compiler does not know it (`ad_*`).
   - It keeps nothing alive. `t` dies after its last use by name, so a
     program must use `t` later, as in `_ = t` or `_ = t^` (`ad_keep*`,
     `ad_no_keep`). A use after that death is undefined.
   - It never becomes invalid and conflicts with no argument (`ad_two*`,
     `ad_and_target`). A change through it is seen by `t` (`ad_store_keep`).
   - The origin must be written, else `noMatchingInit`; the address is an
     `Int`, not a `UInt` (`ad_no_origin`, `ad_uint`). With
     `ImmUntrackedOrigin` it only reads (`ad_neworigins`).
     `Pointer[T, o].unsafe_dangling()` is a pointer to nothing, for length 0
     (`ad_dangling*`, `lj_bytes`).
   - `Int(xs.unsafe_ptr()) + i * size_of[T]()` is the address of element `i`
     (`ad_size`, `ad_list_off`).
   - A method that takes `self` to read can change what a pointer field with
     `MutUntrackedOrigin` points to (`ad_field_readself`). A
     `-> ref[MutUntrackedOrigin] T` result does not keep the struct alive
     (`ad_ret_ref_after`).
2. **Memory of the program's own.** `alloc(Layout[T](length=n))` and
   `alloc[T]({length = n})` give an `Allocation[T]`, whose
   `unsafe_ptr()` points to `n` places with no value in them (`al_*`).
   - `p.unsafe_write(v)` puts `v` there and destroys nothing. It moves a
     value and a variable at its last use, and copies otherwise
     (`al_lastuse`, `al_notlastuse`, `al_overwrite`). `p[] = v` destroys the
     old value, so it is only defined where there is one.
     `unsafe_take_pointee()` moves the value out, `unsafe_deinit_pointee()`
     destroys it, and `unsafe_store` and `unsafe_load` write and read a number.
   - `dealloc(a^)` frees the memory and destroys no value in it.
   - An `Allocation` cannot be copied (`implicitCopy`) and must be given away
     on every path, with `dealloc(a^)`, `return a^`, `a^.unsafe_leak()` or
     another owner, also on the path that raises: a call that may raise, with
     no `try` around it, needs that no such memory is held then
     (`an_raise*`). Otherwise the program is `missingExplicitDestruction`. A
     struct that holds one needs a `__deinit__`, else `recursiveStruct`
     (`al_field*`, `an_field_nodeinit*`), and one that gives the memory away,
     else `missingExplicitDestruction` of `self` (`an_field_noinit`). An
     `__init__` that may raise after it asked for the memory is rejected in the
     same way (`an_field_raise_early`).
   - After `dealloc(a^)` or `var b = a^`, a use of `a` or of a pointer from it
     is `uninitializedUse` (`al_after`, `al_ptr_then_move`).
   - Two pointers into one allocation are pointers into one origin, so
     `p.swap_pointees(q)` and `q.unsafe_write_move_from(p)` are
     `argumentExclusivity` (`al_swap`, `al_move_from`).
   - `unsafe_leak()` gives a pointer with `MutUntrackedOrigin`, which a struct
     can keep in a field (`ad_field`, `lj_buf`). `Allocation(unsafe_owned_ptr=p,
     layout=…)` takes it back to be freed.
3. **`OwnedPointer(v)`** is a list of one element that cannot grow (`ow_*`).
   - `o[]` is a place in `o["value"]`: assigning `o`, or passing it `mut`,
     makes a `ref` or a pointer to it invalid, and `o[] = v` does not
     (`ow_ref_*`). It is read-only where `o` is, and `o[]^` is
     `transferFromElement`.
   - It moves and does not copy; `OwnedPointer(other=o)` copies the value
     (`ow_copy*`). `OwnedPointer(c)` copies a value that otherwise needs
     `.copy()`, with no error (`ow_C`, `ow_init_C`), and `ArcPointer(c)` does
     not: `implicitCopy` (`ow_init_arcC`).
   - `o^.into_inner()` gives the value back, after two moves (`ow_into`).
     It has no `==`; `print` needs a value that prints (`ow_eq`, `ow_print*`).
4. **`ArcPointer(v)`** is a shared owner (`ar_*`).
   - A copy of it copies no value. The value dies with its last owner, and
     each owner dies by the settled rule, so `count()` falls after the last
     use of a copy (`ar_count_after*`).
   - `a[]` can be changed through every owner, and through a `read` parameter
     (`ar_read_write`, `ar_field*`, `lj_arcfield`), but `a.ptr()` only reads
     (`ar_ptr`).
   - The origin of `a[]` is `a`. So `f(a[], a[])` with two `mut` parameters is
     `argumentExclusivity`, and `f(a[], b[])` is accepted, although both may be
     one value (`ar_two_mut*`).
   - `is` compares the owners' value by identity and `==` by value (`ar_is`,
     `ar_eq`).

## Not recorded

- Reading freed memory: after the target of an untracked pointer died, after
  `dealloc` through a leaked pointer, or in memory with no value yet.
- **A likely compiler bug.** A `ref` or a pointer to `a[]` of an `ArcPointer`
  stays valid after `a = ArcPointer(…)`, or after `a` is passed `mut`. When
  `a` was the only owner, the value is gone and the program reads freed
  memory. With an `OwnedPointer` the same program is `invalidatedReference`.
  The record is
  [issue-1822-arc-reference.json](../../../docs/conformance/compiler-bugs/issue-1822-arc-reference.json).
  An element of a list in it, `ref r = a[][0]`, stays valid when the list grows
  through a second owner; that needs a check at run time, and is listed there.
- **Another likely compiler bug.** With a condition known at compile time, the value of
  `alloc(l) if True else alloc(l)` dies when it is made, so the program is `missingExplicitDestruction`
  (`an_cond`, `kc_*`), and one with an `ArcPointer` or an `OwnedPointer` reads freed memory. The record is
  [issue-2051-constant-conditional.json](../../../docs/conformance/compiler-bugs/issue-2051-constant-conditional.json).
- A negative `length` ends the program: "`length` must be >= 0". An address
  written as `0` is rejected with "function instantiation failed", with no
  class.
- `WeakPointer` is not in `std.memory` of this nightly. `unsafe_alloc` is in
  `std.memory.alloc`: [memory-library](../memory-library/README.md) has its rule.

## Probes

- `ad_`: addresses and untracked origins; `al_`, `an_`: `alloc`; `ow_`:
  `OwnedPointer`; `ar_`, `arc_`, `am_`: `ArcPointer`; `ms_`: raising, text and arrays.
- `lj_`: the shapes that the Lean kernel
  [Lojok](https://github.com/pmatos/lojok) uses, written anew: a store reached
  through `Pointer[Store, MutUntrackedOrigin]` in a struct field and a
  parameter, structs that point to structs, a growing buffer over leaked
  memory, a column of a list read by address, bytes with a length, and an
  `ArcPointer` shared by two structs.
- `ti_`: memory made thin beside an import of `std.testing`, which the model rejects (`behind.json`, #2501).
