# Views of other values, and some slices of structs

```
def main():
    var xs: List[Int] = [1, 2, 3]
    print((xs^)[1:])   # a view of a list that no variable holds
```

The specification defines the strided slice of a list, `xs[0:3:2]`, the view
that a contiguous slice of a list, array or view gives, and the call
that a slice of a struct is. It marks
a program that holds one of these as outside the subset:

- A slice of a transferred list, `(xs^)[1:]`
  ([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).
- A variable of a view with no initial value, `var a: Span[Int, _]`
  ([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).
- A conditional expression that gives a view, when an arm is no slice of a
  variable or a field and no variable of a view, such as another conditional
  expression or a view that a function returns, or when a list stands beside a
  variable of a view, which may show that list
  ([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).
- A literal passed as a view, an element of which a later argument changes or
  moves, as in `f([x], g(x))` where `g` takes `mut x`. The list is made once
  every argument is evaluated, so it holds the changed value
  ([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).
- A list, a tuple or another generic value whose parts are views, and the
  origin of a whole variable, `origin_of(xs)`
  ([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).
- A slice of a struct whose bound has a type that is no integer, and the
  member `indices` of a `Slice`
  ([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).
- A struct with several `__getitem__`, such as one for a `Slice` and one for
  an `Int` ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)).
- A `ref` bound to the list that a slice gives, as in `ref r = xs[::2]`
  ([#124](https://github.com/pmatos/mojo-grimoire/issues/124)).
- An element or a member of what a strided slice gives, such as
  `xs[::2][0]`, which is no place
  ([#206](https://github.com/pmatos/mojo-grimoire/issues/206)).

A parameter written `ref s: Span[Int, _]` takes only a view in Mojo. The
specification also accepts a list, an array or a list literal there, and
converts it as for a `read` parameter
([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).

A contiguous positional slice of a stored String, read or assigned,
gives `ambiguousStringSlice`. A strided read gives `noMatchingMethod`
([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
