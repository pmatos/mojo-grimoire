## A place used after a typed literal transfers it

```
def main():
    var b: List[Int] = [1]
    var q: List[List[Int]] = [b^]
    print(b)
```

The compiler rejects the use of `b` after the literal moves it, and a
second `b^` beside `[[b[0]], b^]` as an argument; the specification
accepts both, and their runs get stuck
([#758](https://github.com/pmatos/mojo-grimoire/issues/758)).
