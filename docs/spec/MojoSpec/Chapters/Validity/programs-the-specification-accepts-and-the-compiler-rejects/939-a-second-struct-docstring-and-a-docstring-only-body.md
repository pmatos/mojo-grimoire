## A second struct docstring, and a body that is only a docstring

```
struct S:
    """Doc."""
    "b"
    var x: Int

def main():
    print(1)
```

The compiler takes only the first string literal of a struct's body as
its docstring, so `"b"` is a bare expression, and a body that holds only
a docstring is empty. The specification skips each string literal alone
on its line, and prints `1`. It also rejects a struct docstring that
spans lines, which the compiler accepts
([#939](https://github.com/pmatos/mojo-grimoire/issues/939)).
