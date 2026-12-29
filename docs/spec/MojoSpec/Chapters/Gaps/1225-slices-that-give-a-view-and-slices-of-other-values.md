# Views of other values

```
def main():
    var xs: List[Int] = [1, 2, 3]
    print((xs[0:][1:] if len(xs) > 2 else xs)[1])   # an element of a view or of the list
```

The specification defines the strided slice of a list, `xs[0:3:2]`, the view
that a contiguous slice of a list, array or view gives, and the call
that a slice of a struct is. It marks
a program that holds one of these as outside the subset:

- A conditional expression with a list beside a view, when the type of the view does not say
  which variable it shows, as with a slice of a slice or a view that a function returns: it may show that list
  ([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- The members `apply` and `count` of a view, `as_ref` of an empty one, and its private members other than
  `_len` and `_data`
  ([#1813](https://github.com/pmatos/mojo-grimoire/issues/1813),
  [#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
- The representation, `repr(s)`, of a parameter `s: Span[T, _]`, which tells
  whether the view that the caller gives may change its elements
  ([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).

A contiguous positional slice of a stored String, read or assigned,
gives `ambiguousStringSlice`. A strided read gives `noMatchingMethod`.
