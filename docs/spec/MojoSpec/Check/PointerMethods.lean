import VersoManual
import MojoGrimoire.Check.PointerMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of a pointer" =>

:::moduleDocs
:::

`Pointer(to=p)` makes a pointer to the value in the place `p`, and `p[]` is the
place that the pointer `p` points to.

:::readable MojoGrimoire.Check.pointerMaker MojoGrimoire.Check.pointerTo MojoGrimoire.Check.pointedSelf MojoGrimoire.Check.pointerMakerSig
*Rule: making a pointer.* `Pointer(to=p)` takes any place. The pointer has the
origin of the place and can change its target when the place can change. It does
not copy the value. The pointer that an iterator function makes of an argument that it borrows only reads.
:::

:::readable MojoGrimoire.Check.fromAddress MojoGrimoire.Check.fromAddressSig MojoGrimoire.Check.pointerAddress MojoGrimoire.Check.danglingName MojoGrimoire.Check.danglingPointer
*Rule: addresses.* `Int(p)` is the address of the target of `p`.
`Pointer[T, o](unsafe_from_address=n)` is a pointer to the value of type $`T` at
the address $`n`. The type must give the origin, because a number does not.
`Pointer[T, o].unsafe_dangling()` points to nothing. It can be compared and
converted to a number.
:::

:::readable MojoGrimoire.Check.storagePointers
*Rule: pointers to the storage of a list.* `xs._storage_ptr()` is a pointer to the first element of the list
`xs`, and `xs._unsafe_next_uninit_ptr()` one to the place behind its last element. The origin
of the first is `xs` itself, so it stays valid when `xs` grows, though its elements may move then.
The origin of the second is the elements, as that of `xs.unsafe_ptr()` is, so it ends when `xs` grows:
```
var xs: List[Int] = [1, 2, 3]
var p = xs._storage_ptr()
var q = xs._unsafe_next_uninit_ptr()
xs.append(4)
print(Int(p) != 0)    # True
print(Int(q) != 0)    # invalidatedReference
```
No other type has these methods.
:::

:::readable MojoGrimoire.Check.elementsPointer MojoGrimoire.Check.textPointer MojoGrimoire.Check.bytePointer
*Rule: pointers to elements.* `xs.unsafe_ptr()` is a pointer to the first element of
a list, an array or a view. Its origin is the elements of a list, or the array
or the view itself. `s.unsafe_ptr()` is a pointer to the first byte of the String
`s` that only reads, and `s.unsafe_ptr_mut()` one that may change the bytes. For a view of `s` it
is a pointer to the first byte that the view shows, with the origin of `s`, and for a
`StaticString` one to a byte that lives as long as the program. Both only read.
:::

:::readable MojoGrimoire.Check.layoutMethods
*Rule: sizes.* `size_of[T]()` is the number of bytes of a value of type $`T`,
and `align_of[T]()` the number that its address is a multiple of.
:::

:::readable MojoGrimoire.Check.newMethod MojoGrimoire.Check.stackMethod MojoGrimoire.Check.bracketMark MojoGrimoire.Check.typedMethods
*Rule: new memory.* `unsafe_alloc[T](n)` gives a pointer to `n` places for values
of type $`T`, with no value in them, whose origin is `MutUntrackedOrigin`. An
`alignment` may follow by keyword. `unsafe_stack_allocation[n, T]()`, also
called `stack_allocation`, gives places that last as long as the call of the
function that asks for them.
:::

:::readable MojoGrimoire.Check.helperMethods
*Definition: the methods made of others.* `p.write(v)`,
`p.unsafe_write(copy=x)`, `p.unsafe_write(init_with=f)`,
`p.unsafe_write_move_from(q)`, `p.swap_pointees(q)` and
`p.unsafe_deinit_pointee_with(f)` stand for other methods and calls (the section
on vectors in memory).
:::

:::readable MojoGrimoire.Check.castMethods MojoGrimoire.Check.castResult
*Rule: casts.* A cast gives a pointer to the same address with another type:

- `p.unsafe_bitcast[U]()` points to a value of type $`U`;
- `p.unsafe_origin_cast[o]()` has the origin $`o`, which must allow as much as
  that of `p` does, `typeMismatch` otherwise;
- `p.unsafe_mut_cast[True]()` can change its target, and
  `p.unsafe_mut_cast[False]()` can only read it.
:::

:::readable MojoGrimoire.Check.spanMethod MojoGrimoire.Check.changesTarget
*Rule: views and writes.* `Span(unsafe_ptr=p, length=n)` is a view with the
origin of `p`. It can change its elements when `p` can change its target. `unsafe_write`, `unsafe_store`,
`unsafe_take_pointee`, `unsafe_deinit_pointee` and `unsafe_free` need a pointer that can
change its target, `noMatchingMethod` otherwise.
:::

:::readable MojoGrimoire.Check.offsetPlace MojoGrimoire.Check.pointeeMethod MojoGrimoire.Check.pointerOnly MojoGrimoire.Check.movesPointer MojoGrimoire.Check.anyPointer MojoGrimoire.Check.pointerText MojoGrimoire.Check.pointerMethod
*Definition: the methods.* These are the methods of a pointer to a value of
type $`T`:

- `p[]` is the place of the target, and `p[i]` the place $`i` values further;
- `p.unsafe_offset(i)` and `p + i` give a pointer with the same type;
- `p - q` and `p.offset_from(q)` give the number of values between two targets;
- `p.as_imm()` gives a pointer with the same origin that only reads;
- `p.copy()` gives the same pointer;
- a hidden method gives the text of the address, for `print(p)` and `String(p)`;
- `p.unsafe_write(v)`, `p.unsafe_store(v)`, `p.unsafe_load()`,
  `p.unsafe_take_pointee()` and `p.unsafe_deinit_pointee()` write, read and end
  the target;
- `p.unsafe_free()` gives back the memory that starts at the target, and ends no
  value in it;
- the six comparisons compare the places of two pointers, whatever their
  origins.

The first two, `unsafe_offset`, the casts of the type and the origin, and the comparisons read the pointer alone. Any
other method is a call that is given the pointer.
:::

:::readable MojoGrimoire.Check.spreadError?
*Rule: a pointer that has no lanes.* The methods that move lanes with gaps between them need a pointer to a number that
is no `Bool`, and one that can change its target when they write. Any other pointer is a `typeMismatch`.
:::

:::readable MojoGrimoire.Check.viewHeld MojoGrimoire.Check.heldShown MojoGrimoire.Check.viewMade MojoGrimoire.Check.makesHeld MojoGrimoire.Check.heldFrom? MojoGrimoire.Check.viewHeldSig
*Rule: a view in a field.* A field of the type `Span[T, Self.o]` takes any view of
elements of type $`T`, and the origin of the field is the origin of that view. What is
read from the field is a view again, with every method of one. Neither
step copies an element. A list given to the field becomes a view of its elements by an
initializer (`viewMade`).
:::

:::readable MojoGrimoire.Check.viewsHeldSig MojoGrimoire.Check.viewsShownSig MojoGrimoire.Check.viewsSig?
*Rule: a list of views in a variable.* The list that `s.split()` gives is an ordinary list
whose elements have the type of a view with the origin of the text. Reading it as a list of
views, as `print` and `join` do, copies no element.
:::

:::readable MojoGrimoire.Check.bytesMethod MojoGrimoire.Check.shownMethod MojoGrimoire.Check.textAtMethod MojoGrimoire.Check.bytesAtMethod MojoGrimoire.Check.readingOnly
*Definition: pointers and texts for C.* `s.as_c_string_span()` gives a text for a C
function, which ends at a zero byte. It counts as a change of `s`, so `s` must be
a place that can change, and it ends when `s` changes again. A pointer to a character of C becomes a
text for C with the same origin, and a text for C gives its pointer back, which
only reads. It also gives a view of its bytes, without the zero one. No program can write the names of these methods.
:::

```pins
MojoGrimoire.Check.viewsSig? 6926459391177032739

MojoGrimoire.Check.pointerMaker 12219713390485648566

MojoGrimoire.Check.pointerTo 11412819247209104617

MojoGrimoire.Check.pointedSelf 13270186223724055293

MojoGrimoire.Check.pointerMakerSig 14623242108682314891

MojoGrimoire.Check.offsetPlace 4381344674726967185

MojoGrimoire.Check.pointeeMethod 9331743194669572804

MojoGrimoire.Check.anyPointer 4824783980437356136

MojoGrimoire.Check.pointerMethod 9544316038429606918

MojoGrimoire.Check.fromAddress 8827380387636609675

MojoGrimoire.Check.fromAddressSig 9587841991598278922

MojoGrimoire.Check.pointerAddress 10168247563168002353

MojoGrimoire.Check.danglingName 16081533698999480460

MojoGrimoire.Check.danglingPointer 12058928834611158674

MojoGrimoire.Check.elementsPointer 938667512526326167

MojoGrimoire.Check.textPointer 12389135322582095914

MojoGrimoire.Check.layoutMethods 5662649640466169279

MojoGrimoire.Check.castMethods 16847749157389596537

MojoGrimoire.Check.castResult 18112774990283240805

MojoGrimoire.Check.spanMethod 13065587692418782616

MojoGrimoire.Check.changesTarget 18130316755445844790

MojoGrimoire.Check.bytePointer 6324585373965334464

MojoGrimoire.Check.newMethod 10538487251561863877

MojoGrimoire.Check.stackMethod 12737774219673806655

MojoGrimoire.Check.bracketMark 4380879432126356896

MojoGrimoire.Check.typedMethods 9175084370333224235

MojoGrimoire.Check.helperMethods 13410310451414908939

MojoGrimoire.Check.bytesMethod 10440172208237109648

MojoGrimoire.Check.shownMethod 4309606205869960858

MojoGrimoire.Check.textAtMethod 11480898116035118798

MojoGrimoire.Check.bytesAtMethod 15677018632433185522

MojoGrimoire.Check.readingOnly 16909270429275322951

MojoGrimoire.Check.viewHeld 9245946918251425111

MojoGrimoire.Check.heldShown 14279511813677129652

MojoGrimoire.Check.viewHeldSig 1755154761758130295

MojoGrimoire.Check.pointerOnly 11607689418876455170

MojoGrimoire.Check.pointerText 7408285378292199880

MojoGrimoire.Check.viewMade 4211362059204879817

MojoGrimoire.Check.makesHeld 10136256995770822630

MojoGrimoire.Check.heldFrom? 5303057362812045002

MojoGrimoire.Check.storagePointers 11168879669073448895

MojoGrimoire.Check.viewsHeldSig 1879226384652055203

MojoGrimoire.Check.viewsShownSig 6591193845445089504

MojoGrimoire.Check.spreadError? 150544964831878595

MojoGrimoire.Check.movesPointer 17155252574148094516
```
