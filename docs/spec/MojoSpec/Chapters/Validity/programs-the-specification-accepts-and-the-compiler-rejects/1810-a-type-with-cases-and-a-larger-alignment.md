## A type with cases and a larger alignment

```
@align(16)
enum E:
    case a
    case b


def main():
    print(E.a == E.b)
```

The compiler rejects the comparison, and a `match` of such a value: the
alignment adds room to the type, which must be no larger than its cases need.
Without either, the program runs. The specification gives `@align` no
meaning beyond the form of its argument, and prints `False`
([#1810](https://github.com/pmatos/mojo-grimoire/issues/1810)).
