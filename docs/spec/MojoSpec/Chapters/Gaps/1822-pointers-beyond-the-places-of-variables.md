# Pointers beyond the places of variables

```
def main():
    var x = 1
    var p = Pointer(to=x)
    var o = Optional(p)   # a pointer in an optional value
    print(p)              # the address that a pointer holds, as text
```

The specification defines the pointers that `Pointer(to=p)`, `unsafe_ptr` and
an address make, their types and origins, and when they are valid. It has none
of these
([#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)):

- The text of a pointer, `print(p)` or `String(p)`. The numbers that addresses
  have are not specified, so the output of `print(Int(p))` is not either.
- Bytes of a list, a text, a pointer or an optional value, as in
  `xs.unsafe_ptr().unsafe_bitcast[Int]()` for a list `xs` of texts
  ([#1903](https://github.com/pmatos/mojo-grimoire/issues/1903)).
- Whether two texts have the same bytes in memory, as in
  `s.unsafe_ptr() == t.unsafe_ptr()` after `var t = s`. The specification gives
  each String its own bytes.
- The types `MaybeUninit`, `ManagedAllocation` and `Alignment`, the methods of an
  `Allocation` that fill it, and the methods of a pointer that gather a vector from
  places apart, `strided_load` and `gather`.
- A pointer to places of variables in a tuple, in an optional value or in a field of a
  struct, and a struct with an origin parameter, `struct V[o: Origin]`.
- A pointer with an origin of any value, such as `MutAnyOrigin`, in a function
  with a variable whose destruction runs code. Each use of the pointer keeps
  every variable in scope alive.
- A parameter `ref [o] a: T` with an origin that the function names, an
  origin parameter `[o: Origin[mut=m]]`, and a parameter of the type `Pointer`
  with no argument in brackets.
- An index into what a call or an operator gives, such as `(p + 1)[]` and
  `[1, 2][0]` ([#206](https://github.com/pmatos/mojo-grimoire/issues/206)).
- The origin of a literal, `origin_of(3)`, which the compiler rejects as
  `escapingReference`.
