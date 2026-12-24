# Pointers beyond the places of variables

```
def main():
    var x = 1
    var p = Pointer(to=x)
    var o = Optional(p)   # a pointer in an optional value
    print(Int(p) != 0)    # the address that a pointer holds
```

The specification defines the pointers that `Pointer(to=p)` makes, their
types and origins, and when they are valid. It has none of these
([#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)):

- The address of a pointer: `Int(p)`, `print(p)`, a pointer that is made of an
  address, `unsafe_ptr`, `unsafe_write`, `alloc`, and a cast to an untracked
  origin.
- The types `OwnedPointer` and `ArcPointer`.
- A pointer in a tuple or in an optional value.
- A static method that is called with the origins of its struct, `V[origin_of(x)].make(x)`.
- A type of a struct that names some of its parameters, some of them origins, and leaves the
  rest open with `...`, as in `V[n=3, ...]`.
- A view in brackets whose type names a whole variable, as in
  `f[Span[Int, origin_of(xs)]](Span(xs))`, and a variable that holds a view as the
  argument for `mut x: T` with a type parameter `T`.
- A list of `StringSpan` values as the argument for `xs: List[T]`, as in
  `f([s[byte=0:2]])`.
- A pointer with an origin of any value, such as `MutAnyOrigin`, in a function
  with a variable whose destruction runs code. Each use of the pointer keeps
  every variable in scope alive.
- A parameter of the type `Pointer` with no argument in brackets.
- An index in an origin that is no number, as in `ref [self.xs[i]] T`, and a
  reference with an origin of any value, `ref [MutUnsafeAnyOrigin] T`.
- An origin that the call writes, as in `f[origin_of(x)](x)`.
- An index into what a call or an operator gives, such as `(p + 1)[]` and
  `[1, 2][0]` ([#206](https://github.com/pmatos/mojo-grimoire/issues/206)).
- The origin of a literal, `origin_of(3)`, which the compiler rejects as
  `escapingReference`.
