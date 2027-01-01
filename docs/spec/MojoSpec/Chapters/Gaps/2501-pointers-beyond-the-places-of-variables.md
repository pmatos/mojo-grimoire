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
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)):

- The numbers that addresses have, and with them the output of `print(p)` and
  `print(Int(p))`.
- Bytes of a list, a text, a pointer or an optional value, as in
  `xs.unsafe_ptr().unsafe_bitcast[Int]()` for a list `xs` of texts
  ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- Whether two texts have the same bytes in memory, as in
  `s.unsafe_ptr() == t.unsafe_ptr()` after `var t = s`. The specification gives
  each String its own bytes.
- The type `Alignment`, the member `alignment`, and the methods of an
  `Allocation` that fill it
  ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- A list with views of any origin, the empty view `StringSpan[origin_of(s)]()`, `{}` as the default value of a
  parameter that takes a view or as a new value of a variable that holds one, and a view that is made of a pointer to one variable, as in
  `Span(unsafe_ptr=Pointer(to=x), length=1)`.
- A value in the spare room of a list, behind its last element, as in
  `xs._unsafe_next_uninit_ptr()[] = 9`. The specification gives these places addresses
  but no values ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- A pointer to places of variables in a collection that is no list, array, tuple, dictionary or optional value. Pointers
  to two variables in one literal of a dictionary, and `d[k] = []` and `d[k] = None` where the values of `d` hold pointers
  ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- Some of the calls that end a reference to an element of a list: `Bool(s)` and `s.copy()` for a
  view `s` of lists, a loop over `reversed` or `enumerate` of a view that no variable holds, and a call that
  is given a parameter `s: Span[List[T], _]` of the function. The specification lets the reference stay valid
  ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- A type of a struct that names some of its parameters, some of them origins, and leaves the
  rest open with `...`, as in `V[n=3, ...]` ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- A view of a text in brackets whose type names its origin, as in `f[StringSpan[origin_of(s)]](s)`, and a
  variable that holds a view as the argument for `mut x: T` with a type parameter `T`.
- Operators other than the comparisons on lists of pointers, as in `xs + ys`, a list literal of `Span` values, and the
  hash of a struct with an origin parameter.
- A list of `StringSpan` values as the argument for `xs: List[T]`, as in
  `f([s[byte=0:2]])`.
- A parameter of the type `Pointer` with no argument in brackets.
- An index in an origin with a comprehension, a `:=` or a call with parameters, as in `origin_of(xs[f[3]()])`, and a
  reference with an origin of any value, `ref [MutUnsafeAnyOrigin] T`.
- An origin that the call writes, as in `f[origin_of(x)](x)` ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- An initializer with a parameter `ref [Self.o] a: List[Self.T]`, in a struct that has the type parameter `T`
  beside the origin `o`.
- A closure that captures a pointer by `var`, a parameter of a closure whose type names an origin, and an
  index into a list in a closure that captures a pointer to an element of the list too and is never called, which is an error
  ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- A loop over `enumerate(xs)` where the elements of `xs` hold a pointer whose origin only a parameter of the function
  gives, as in `def f[o: ImmOrigin](xs: List[Pointer[Int, o]])`, and one over `enumerate(zip(xs, ys))` of lists of such
  values ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- An owned argument `var a` to which a value points that nothing uses. The reference version destroys `a` before the
  destructor of that value runs. The specification runs the destructor first, as for a variable
  ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- A struct with an origin parameter as the argument of a generic struct of the program in a signature, as in
  `z: Keep[V[o]]` where no other parameter names `o`, the origin that the type of a parameter names, as in `V[z.o]` for `z: V[_]`, and a dictionary literal of such
  structs as an argument. `Keep[V[o]]` where `V` needs a `MutOrigin` and the function has an `[o: ImmOrigin]`, and
  `Keep[V[origin_of(x)]]` for an argument `ref x`, are errors that the specification does not find. It rejects a generic function that gives a tuple of two copies of a value which may change
  something through a pointer ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
