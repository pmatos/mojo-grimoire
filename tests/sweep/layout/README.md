# Feature: the layout of values in memory

A feature of the rule loop (#1903)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It says how many bytes each type takes, where each part of a value starts,
which addresses stay the same, and what a program sees when it reads or
writes a value through a pointer of another type. Pointers made from an
address, rule 1 of [allocations](../allocations/README.md) (#1822), compute
with these numbers. When a value stops being there is a rule of
[lifetimes](../lifetimes/README.md) (#1592).

## Rule

This rule explains the recorded result of every probe in this folder. All
numbers are bytes on x86-64.

1. **Size and alignment.** `size_of[T]()` and `align_of[T]()` are:

   | Type | Size | Alignment |
   |---|---|---|
   | a number of `n` bits, `Int` and `UInt` (64) included | n / 8 | the same |
   | `Bool` | 1 | 1 |
   | a vector of `n` lanes of numbers | n times the lane | the same |
   | a pointer, a function, `ArcPointer`, `OwnedPointer` | 8 | 8 |
   | `StaticString`, `StringSpan`, `Span`, `Allocation`, `range(b)`, `range(a, b)` | 16 | 8 |
   | `String`, `List` | 24 | 8 |
   | `range(a, b, c)` | 32 | 8 |
   | `Error` | 40 | 8 |
   | `Dict`, `Set` | 64 | 8 |
   | `NoneType` | 0 | 1 |

   What a collection holds makes no difference, as its elements are
   elsewhere (`sz_collections`, `sz_text`, `sz_pointers`, `sz_ranges`).
   - A struct and a tuple hold their fields in the order of declaration.
     Each field starts at the first multiple of its own alignment after the
     field before it. The alignment of the whole is the largest of its
     fields, or 1, and its size is rounded up to a multiple of it. A field
     never uses the padding inside the one before it (`of_fields`,
     `of_tuple`, `sz_struct`, `sz_tuple`). A struct with no fields has
     size 0 (`sz_struct_empty`).
   - `@align(n)` raises the alignment of a struct to `n`, and so its size
     (`sz_align`, `of_align`). A smaller `n` changes nothing (`al_low`), and
     the first written counts when there are several (`al_several`). A
     variable, an element and memory of `alloc` start at a multiple of it
     (`al_addresses`, `al_list`, `al_alloc`).
   - An array of `n` elements is `n` times the size of one, with the
     alignment of one, also when `n` is 0 (`sz_array`, `of_array`).
   - An `Optional` holds its value first, then a flag of one byte, and is
     rounded up as a struct is (`sz_opt_flag`, `of_optional`). It has no
     flag, and the size of its value, when the value is a `String`, a
     `List`, a pointer, a view of text or of a list, an `ArcPointer`, an
     `OwnedPointer`, an `Allocation`, or a tuple with such a part at any
     depth (`sz_opt_no_flag`, `sz_opt_tuple`). A struct, an array, a `Dict`,
     a `Set`, an `Error`, a function and another `Optional` do take a flag,
     whatever they hold (`sz_opt_flag_after_all`, `sz_opt_nested`).

2. **Where parts are.** The address of a part is that of the whole plus the
   part's offset, so a struct and its first field have the same address
   (`of_first_field`). The elements of a list are one size apart, and
   `unsafe_ptr()` points to the first (`of_list*`, `of_pointer_step`). A
   slice of a list or of a text points into what it was taken from
   (`of_list_slice`, `of_text_slice`).

3. **Which addresses stay.**
   - A variable keeps its address for its whole scope. An assignment, by its
     name or through an address, puts the new value in the same place, and
     either way of reading sees it (`st_assign*`).
   - The elements of a list keep their address when the list moves, also
     into a field or into another list, and in `clear`, `pop`, `swap` and an
     `append` within the capacity. So they do when the list that holds the
     list grows (`st_list_*`, `st_append_within`, `st_grown_outer`). A copy
     has elements elsewhere (`st_list_copy`). A list that outgrows its
     capacity puts them elsewhere, and the old address is then freed.
   - A built `String` of at most 23 bytes holds its text inside itself, at
     its own address, so the text moves with it (`st_text_inline*`,
     `st_text_built`). A longer one holds it elsewhere, and a move keeps its
     address (`st_text_move`). A String made from a literal points to the
     literal, however short (`st_text_literal`). Copies share a text that is
     elsewhere until one of them changes (`st_text_copy`).
   - `__init__` builds a value that is no register type at the address where
     the variable will be (`ca_self`).

4. **What a callee sees.** An argument passed `mut` or `ref` is the caller's
   place (`ca_mut_ref`). One passed `read` is too, unless its type is a
   *register type*: then the callee gets a copy, made at the call, at an
   address of its own. A store through an address to the caller's variable is
   seen by the callee in the first case and not in the second
   (`ca_store_*`). `self` follows the same rule (`ca_self`).
   - Register types are the numbers, `Bool`, vectors, pointers, views of
     text and of lists, ranges, `ArcPointer`, `OwnedPointer`, a struct that
     declares `RegisterPassable` or `TrivialRegisterPassable`, and an
     `Optional` or a tuple of register types only.
   - `String`, `Error`, `List`, `Dict`, `Set`, an array of anything, and a
     struct that declares neither are not, however small.

5. **Bytes.** A number is its bytes, lowest first, a signed one in two's
   complement, and a float in the IEEE 754 format of its size. `True` is the
   byte 1 and `False` the byte 0. So a pointer of another type reads what
   those bytes make in its own type, and a store through it changes exactly
   the bytes it covers, in one field, across several, or in an array, a
   vector or the elements of a list (`by_*`). A pointer to the first field
   and one to the whole struct reach each other's bytes
   (`by_whole_from_first`, `by_first_from_whole`).

6. **Vectors.** `p.unsafe_load[width=w]()` reads `w` numbers from the target on
   as the lanes of a vector, and `p.unsafe_store[width=w](v)` writes them
   (`ln_load*`, `ln_store*`). A store takes `w` from `v` when it is not given,
   and a number fills all lanes (`ln_store_inferred`, `ln_store_fill`). An
   offset may stand first among the arguments (`ln_load_offset`,
   `ln_store_offset`). Only a pointer to a number has them, and one to a
   `Bool` has not (`ln_bool*`, `ln_strings`).

7. **What a pointer points to.** `p.unsafe_offset(n)`, `p.as_imm()` and a cast
   of `p` point into the variable that `p` points to, whatever that is called:
   in `Pointer(to=offset[0]).unsafe_offset(1)` the variable `offset` has nothing
   to do with the parameter of that name (`nm_*`). The same holds in a method,
   where the target is a part of `self` (`ns_*`).

## Left out

These are not recorded, since their result is not defined or not repeatable.

- An address itself. The probes print differences and comparisons.
- The bytes of padding, and those of an `Optional` with no value.
- A read or a write after the value has gone, below in
  [lifetimes](../lifetimes/README.md), or outside of it.
- A read at an address that is no multiple of the type's alignment, except
  with `unsafe_load`, which needs only that of one lane (`by_vector_load`).
- A vector of `Bool` in memory. `size_of` gives it one byte for each lane,
  and it is stored with one bit for each, so an array or a list of them does
  not lie as rule 1 says. Known upstream as `modular/modular#8010`.
- A call whose only sight of a local variable is through an address, when
  nothing after the call keeps the variable alive but `_ = x`. At -O0 the
  callee may read garbage, because the compiler marks the call as a tail
  call. Known upstream as `modular/modular#7241`.
- A read or a write through an address of a place that a running function
  holds as an argument. Where the function is not inlined, the default build
  takes for granted that nobody else reaches the place: such a write to a
  field of a `mut self` is lost, or an `Int` passed `mut` keeps what the
  function gave it. At -O0 the write is there, and so it is in the model.

## Probes

`size` holds the sizes and alignments (`sz_*`), `part` the places of parts
(`of_*`), `stay` the addresses that stay or change (`st_*`), `callee` those a
callee sees (`ca_*`), and `bytes` the reads and writes at another type
(`by_*`). `align` holds structs with `@align` (`al_*`), `vector_align` vectors (`al_vectors`), and `lanes` the loads
and stores of vectors (`ln_*`). `change` has functions and methods that change
a part of memory read at another type, passed as an argument (`ch_*`).
`names` has variables that are called as a parameter of a library method is
(`nm_*`), and `names_self` pointers to the parts of `self` (`ns_*`).
`kept` has structs that keep the address of their own list while they are
built, returned or moved (`kp_*`), and copies of a list whose address is known
(`cp_*`): a copy has memory of its own. `text_span` makes views of the bytes of
a text from an address (`ts_*`).
`fresh` writes memory from `alloc` at another type than it was made for, whole or
byte by byte, and calls `alloc` without an import (`fr_*`). `order` has the
targets of assignments through a pointer: `p[unsafe_offset=i] = e` finds the
target before it evaluates `e`, also for `+=` (`or_*`).
`library` holds the sizes of more types of the library: collections, ranges,
`Variant`, `Slice` and optional values of them (`li_*`).
`elements` prints how many bytes the elements of a list take, with
`byte_length()`, which needs no address (`el_*`).

The rule was also tested on random programs, not recorded here, at -O0 and
-O3: 34 programs of 14 random structs and 25 other random types each, nested
up to four deep, with random reads and writes at other types. Of their 2,638
printed lines the rule predicts each one.

## Status

Every probe is recorded, and the rule explains each result. The model has rule 1
(`lean/MojoGrimoire/Core/TypeLayout.lean`), addresses
(`lean/MojoGrimoire/Interp/AddressBook.lean`) and memory read at another type
(`Window.lean` beside it). It is behind on 12 probes (`behind.json`, each under the issue that it
waits for). The `st_text_*` ones need the bytes of a text (#1329): the model does not say whether
two texts share them, nor whether a short text lies inside its variable. The others are the sizes of three types of the
library, a `self` that passes in registers (`ca_self`, #1329) and a write across the padding of a struct
(`by_struct_across`, #1329).
