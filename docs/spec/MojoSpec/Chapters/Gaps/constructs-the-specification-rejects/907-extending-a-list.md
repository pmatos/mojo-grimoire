## Extending a list

```
def main():
    var xs: List[Int] = [1, 2, 3]
    xs.extend([4, 5])
    print(len(xs))
```

The compiler's `List` has `extend`, with overloads that take a list, whose
elements it moves, a span, such as an array, whose elements it copies, and
on a list of `Int`s an `Int`, which it appends. The specification has no
`extend` yet ([#907](https://github.com/pmatos/mojo-grimoire/issues/907)).
