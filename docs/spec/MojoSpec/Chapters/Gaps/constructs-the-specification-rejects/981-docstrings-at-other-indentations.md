## A struct's or a field's docstring at another indentation

```
struct S:
    var x: Int
  """The field x."""

def main():
    print(1)
```

The compiler reads a field's docstring left of the field, as long as it
stands right of the `struct`, and a struct's docstring right of its
members, and prints `1`. The specification reads both only at the
members' indentation, and rejects the program
([#981](https://github.com/pmatos/mojo-grimoire/issues/981)).
