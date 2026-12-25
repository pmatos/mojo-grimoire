## An unused function value

```
def bad() -> Int:
    var k: Int = [1, 2]
    return k


def main():
    var f = bad
    print(1)
```

The specification instantiates `bad` when its name supplies a function
value. It reports `noMatchingInit` because the list has two elements.
The compiler reports the same error at `-O0`. At `-O1`, `-O2` and
`-O3` it accepts the program and prints `1`. The value of `f` is never
used. By the [ruling](https://github.com/pmatos/mojo-grimoire/issues/1184) the
difference is a compiler bug, as in D-0014. A name that no variable
keeps, as in `_ = bad`, instantiates nothing, and both accept it.
