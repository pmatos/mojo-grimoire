# Slices that give a view, and slices of other values

```
def main():
    var xs = [1, 2, 3]
    print(xs[0:2])          # a view into xs

    var a = [1, 2, 3]^      # an Array
    var s = "hello"
```

The specification defines the strided slice of a list, `xs[0:3:2]`. It
marks a program that holds one of these as outside the subset:

- A slice of a list with no step, or with a step of type `None`, such as
  `xs[0:2]`. The compiler gives a `Span`, a view through which the list is
  read and written
  ([#1225](https://github.com/pmatos/mojo-grimoire/issues/1225)).
- A slice of an array with no step, of an `Int` or a `String`, and of a
  struct with a `__getitem__`
  ([#1289](https://github.com/pmatos/mojo-grimoire/issues/1289)).
- A `ref` bound to the list that a slice gives, as in `ref r = xs[::2]`
  ([#124](https://github.com/pmatos/mojo-grimoire/issues/124)).
- An element or a member of what a slice gives, or a transfer of it, such
  as `xs[::2][0]`, which is no place
  ([#206](https://github.com/pmatos/mojo-grimoire/issues/206)).
