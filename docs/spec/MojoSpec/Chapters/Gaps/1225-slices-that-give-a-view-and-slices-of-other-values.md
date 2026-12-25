# Views of other values

```
def main():
    var xs: List[Int] = [1, 2, 3]
    var s = Span(xs)
    print((s if len(xs) > 2 else xs)[1])   # an element of a view or of the list
```

The specification defines the strided slice of a list, `xs[0:3:2]`, the view
that a contiguous slice of a list, array or view gives, and the call
that a slice of a struct is. It marks
a program that holds one of these as outside the subset:

- A conditional expression that gives a view, when an arm is no slice of a
  variable or a field and no variable of a view, such as a slice of a slice
  or a view that a function returns, or when a list stands beside a
  variable of a view, which may show that list
  ([#1753](https://github.com/pmatos/mojo-grimoire/issues/1753)).
- The members `apply`, `count` and `as_ref` of a view, and its private members
  ([#1813](https://github.com/pmatos/mojo-grimoire/issues/1813),
  [#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)).
- A list, a tuple or another generic value whose parts are views
  ([#1820](https://github.com/pmatos/mojo-grimoire/issues/1820)), and the
  origin of a whole variable, `origin_of(xs)`, in the type of a view
  ([#1822](https://github.com/pmatos/mojo-grimoire/issues/1822)).
- The representation, `repr(s)`, of a parameter `s: Span[T, _]`, which tells
  whether the view that the caller gives may change its elements
  ([#1820](https://github.com/pmatos/mojo-grimoire/issues/1820)).
- A `ref` bound to the list that a slice gives, as in `ref r = xs[::2]`
  ([#124](https://github.com/pmatos/mojo-grimoire/issues/124)).

A contiguous positional slice of a stored String, read or assigned,
gives `ambiguousStringSlice`. A strided read gives `noMatchingMethod`
([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
