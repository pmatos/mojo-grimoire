# The memory library: `std.memory` and its modules

A part of the feature *pointers and origins* (#1822), whose README is in
[pointers](../pointers/README.md). [allocations](../allocations/README.md) has the rules of
`alloc`, `Allocation`, `OwnedPointer` and `ArcPointer`. This folder has what public programs
use beside them: memory without an owner, the functions on blocks of memory, and which
module has which name.

## Rule

1. **Where the names are.**
   - `std.memory` has `alloc`, `dealloc`, `Layout`, `Allocation`, `ThinAllocation`,
     `Alignment`, `OwnedPointer`, `ArcPointer`, `MaybeUninit`, `Pointer` with its forms
     `MutPointer`, `ImmPointer` and `OpaquePointer`, `AddressSpace`, `bitcast`,
     `pack_bits`, `stack_allocation`, `unsafe_stack_allocation`, `forget_deinit`, and
     the functions of rules 4 and 5.
   - It has no `unsafe_alloc`, `ManagedAllocation`, `WeakPointer`, `UnsafePointer`,
     `memcpy` or `Span`. `std.memory.alloc` has `unsafe_alloc` and `ManagedAllocation`,
     and `alloc`, `dealloc`, `Layout`, `Allocation`, `ThinAllocation` and `Alignment`
     too.
2. **Memory without an owner.** `unsafe_alloc[T](n)` gives a pointer to `n` places
   with no value in them, whose origin is `MutUntrackedOrigin` (`ua_*`).
   - `alignment=` may follow, by keyword only. A second argument by position, or no type in
     brackets, is `arityMismatch`, and a `UInt` count `typeMismatch`.
   - `p.unsafe_free()` gives the memory back. It destroys no value, and needs a
     pointer that can change its target, else `typeMismatch` (`ua_free_read`).
   - `p[] = v` ends the old value before it evaluates `v`, as every assignment through a
     raw pointer does (`as_order_*`). So `p[] = p[].copy()` reads a value that is gone.
     Where the end of a value runs nothing, its bytes stay: such a program is defined,
     and `p[] = v` may be the first store (`as_struct*`).
3. **`ThinAllocation[T]`** is an `Allocation` that does not hold its size
   (`th_*`). `a^.into_thin()` makes one, and `t^.unsafe_leak()` or
   `t^.unsafe_with_layout(l)` give it away. It must be given away on every path, and
   `dealloc(t^)` is `typeMismatch`.
4. **Bytes.** (`cp_*`, `mv_*`, `ms_*`, `mz_*`, `cm_*`)
   - `unsafe_memcpy(dest=p, src=q, count=n)` and `unsafe_memmove` take their arguments by
     keyword only, and evaluate them in the order of the text. Both pointers have one
     type. They copy the bytes of `n` values and run no `__init__`. Two pointers with one
     tracked origin are `argumentExclusivity`.
   - `unsafe_memset(p, b, n)` sets each byte of `n` values to `b`, and
     `unsafe_memset_zero(p, n)`, or `unsafe_memset_zero[count=n](p)`, sets them to 0.
   - `unsafe_memcmp(p, q, n)` is -1, 0 or 1. Where the size of a value is a multiple of 4 it
     compares numbers of 4 bytes, and single bytes otherwise, both without a sign.
5. **Values.** (`dn_*`, `um_*`, `uc_*`, `fd_*`) `unsafe_destroy_n(p, n)` destroys `n` values from the first on.
   `unsafe_uninit_move_n[overlapping=b](dest=…, src=…, count=n)` and
   `unsafe_uninit_copy_n` move or copy one by one to places that hold no value. With
   `overlapping=True` they start at the last value when `dest` comes after `src`.
   `forget_deinit(v^)` ends `v` and runs no `__deinit__`.
6. **`OwnedPointer[T]`** (`op_*`)
   - `OwnedPointer(v)` moves the value once. A variable whose type needs `.copy()`
     and that has no `^` is copied, with no error.
   - `OwnedPointer(other=o)` copies the value and does not move it,
     `OwnedPointer(init_with=f)` and `OwnedPointer(unsafe_from_raw_pointer=p)` do neither.
   - `o^.into_inner()` moves the value twice, and `o^.deinit_with(f)` not at all.
   - `o = …`, and `o` passed `mut`, invalidate a `ref` to `o[]` and a pointer to it.
     `o[] = v` does not (`op_ptr_*`, `op_ref_*`).
   - It has no `==`, no `copy` (`notCopyable`), no `unsafe_ptr` and no `take`.
7. **Methods of a pointer** (`pm_*`)
   - `p.write(v)` is there only for a type whose end runs nothing, such as a number, a
     pointer or a struct of these, else `violatedConstraint`.
   - `p.unsafe_write(copy=x)` stores a copy, and `p.unsafe_write(init_with=f)` what `f()`
     gives, with no move. `p.unsafe_write_move_from(q)` moves once.
   - `p.swap_pointees(q)` moves the value of `p`, then that of `q`, then the first again.
   - `p.unsafe_deinit_pointee_with(f)` gives the value to `f` with no move.
   - Pointers have `==`, `<` and the others, by address.
   - A `StaticString` has `unsafe_ptr()`, also a constant or a parameter in brackets that
     is declared as one. A string literal has not (`unknownAttribute`), nor has
     `comptime S = "ab"`.
8. **Sizes.** An `Optional` of a pointer or an owner is as large as what it holds, 8
   bytes, or 16 for an `Allocation`. A struct of the program that starts with a pointer
   makes no such room: its `Optional` is larger by a flag.
9. **The origin of a declared pointer** (`dm_*`). `var p: Pointer[T, origin_of(a, b)] = …`
   uses every place that the origin names. After `a` has been moved it is
   `partiallyDestroyed`, or `uninitializedUse` when `p[]` is read later.
10. **`MaybeUninit[T]`** (`mu_*`) is a place for a `T` that knows nothing about whether a value is there. It is as large as a `T`.
   - `MaybeUninit[T]()` has no value, `MaybeUninit(v)` has `v`, and `MaybeUninit[T].zeroed()` has zero bytes.
   - The end of the place never destroys the value. Where the end of a `T` runs nothing, the place ends by itself. For any
     other `T` a place that no call ends (`m^.unsafe_deinit()`, `m^.unsafe_forget()` or `m^.unsafe_assume_init()`) is
     `missingExplicitDestruction`.
   - `m.write(v)` is there only where the end of a `T` runs nothing, and `m.copy()` only where a copy of a `T` is one of its
     bytes, else `violatedConstraint`. In generic code `write` is `unprovenConstraint`.
   - A place can be moved to another variable only where a move of a `T` is one of its bytes, else `notMovable`.
11. **`ManagedAllocation[T]`** (`managed_*`), from `std.memory.alloc` alone, is made by `a^.into_managed()` or
   `ManagedAllocation(a^)`. It has `len`, `layout()`, `unsafe_ptr()` and `alignment`, and nothing that takes the memory out again. It is moved
   and never copied, and its end gives the memory back. It takes memory only for values whose end runs nothing, else `violatedConstraint`.
12. **A value put into other memory** (`pv_*`). `p.unsafe_write(v)` puts any value, such
    as a list or a struct with a `String`, at an address in memory from the system, or in
    the bytes of a list or an array that has room for it. The bytes beside it stay as
    they are. The value is read and changed there as any other.

## Not recorded

- Reading memory that holds no value yet, or that was given back.
- A `MaybeUninit[Int]` that is moved or copied: with `-O3` its value is lost, which is likely a compiler bug (#177).
- A memory request that the machine cannot give.

## Probes

- `alloc_1`: names and imports, `unsafe_alloc`, `ThinAllocation`. `bytes_*`: rules 4 and
  5, and memory of the function that runs (`sa_*`). `owned_1` and `owned_3`: `OwnedPointer`.
  `methods_1`: sizes, the methods of a pointer, and rule 9. `owned_2`: references to the value of an owner,
  and the order in which `p[] = v` ends the old value. `placed`: rule 12.
- `raw_struct` (`rs_*`): a struct with a list, in memory that held a number first and into which the list was written at its
  place. The model takes that memory for an array of numbers and stops outside the subset (#2501).
- `maybe_*`: rule 10. `managed_1`: rule 11.
- [behind.json](behind.json) lists those that the model does not run: the storage of an
  `Allocation`, `Alignment`, and a few errors, such as `mu_n_list`, whose class is another one in the model.
