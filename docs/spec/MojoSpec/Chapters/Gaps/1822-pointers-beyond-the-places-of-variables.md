# Pointers beyond the places of variables

```
def first[o: ImmOrigin](ref [o] a: Int) -> Int:
    return a

def main():
    var x = 1
    print(first[origin_of(x)](x))    # an origin that the call writes
```

The specification defines the pointers that `Pointer(to=p)`, `unsafe_ptr` and
an address make, their types and origins, and when they are valid. It has none
of these
([#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)):

- The numbers that addresses have, and with them the output of `print(p)` and
  `print(Int(p))`.
- Bytes of a list, a text, a pointer or an optional value, as in
  `xs.unsafe_ptr().unsafe_bitcast[Int]()` for a list `xs` of texts
  ([#1903](https://github.com/pmatos/mojo-grimoire/issues/1903)).
- Whether two texts have the same bytes in memory, as in
  `s.unsafe_ptr() == t.unsafe_ptr()` after `var t = s`. The specification gives
  each String its own bytes.
- The types `MaybeUninit`, `ManagedAllocation` and `Alignment`, the methods of an
  `Allocation` that fill it, and the methods of a pointer that gather a vector from
  places apart, `strided_load` and `gather`.
- A value in the spare room of a list, behind its last element, as in
  `xs._unsafe_next_uninit_ptr()[] = 9`
  ([#1219](https://github.com/pmatos/mojo-grimoire/issues/1219)). The specification gives these places addresses
  but no values.
- A pointer to places of variables in a dictionary or in another collection that is no list, array,
  tuple or optional value.
- Some of the calls that end a reference to an element of a list: `Bool(s)` and `s.copy()` for a
  view `s` of lists, a loop over `reversed` or `enumerate` of a view that no variable holds, and a call that
  is given a parameter `s: Span[List[T], _]` of the function. The specification lets the reference stay valid.
- A loop over a dictionary, which ends references to its values: after `ref r = d[1]` and `for k in d`, a use of
  `r` is an error. The specification lets the reference stay valid.
- A type of a struct that names some of its parameters, some of them origins, and leaves the
  rest open with `...`, as in `V[n=3, ...]`.
- A view in brackets whose type names a whole variable, as in
  `f[Span[Int, origin_of(xs)]](Span(xs))`, and a variable that holds a view as the
  argument for `mut x: T` with a type parameter `T`.
- A list of `StringSpan` values as the argument for `xs: List[T]`, as in
  `f([s[byte=0:2]])`.
- In a function with a variable whose destruction runs code, an expression that only looks at a
  pointer with an origin of any value, such as `MutUnsafeAnyOrigin`, as `p == q` does, and a call that is given
  such a pointer when no variable holds it.
- A parameter of the type `Pointer` with no argument in brackets.
- An index in an origin that is an operation or a call, as in `ref [self.xs[i + 1]] T`, and a
  reference with an origin of any value, `ref [MutUnsafeAnyOrigin] T`.
- An origin that the call writes, as in `f[origin_of(x)](x)`.
