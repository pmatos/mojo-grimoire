## Fields and methods of values that are not places

With `T` a struct with a field `n` and a method `__neg__(self) -> Self`:

```
def main():
    var t = T(1)
    print((-t).n)
```

The compiler reads a field or an element, or calls a method, of any value,
such as the result of an operator or of a call that returns a value. The
specification reads them only on a place or on a call that returns a reference
([#206](https://github.com/pmatos/mojo-grimoire/issues/206)), and only a
place through a struct's subscript getter and setter as far as the section
on subscripts says ([#198](https://github.com/pmatos/mojo-grimoire/issues/198)).
