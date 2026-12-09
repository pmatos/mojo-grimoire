# The arguments of range

```
def main():
    var a: Array[Int, 2] = [1, 2]
    var l = List[Int](range(a[5], [1, 2]))
```

The compiler reports the constant index out of range first; the
specification reports the literal of the wrong length first,
`noMatchingInit` ([#339](https://github.com/pmatos/mojo-grimoire/issues/339)).
