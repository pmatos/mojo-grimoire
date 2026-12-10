## A `var` parameter in a reference's origin

```
def f(var a: List[Int]) -> ref [a] List[Int]:
    return a

def main():
    print(1)
```

The compiler accepts an origin that names a `var` parameter of a type not
used by value, and the program prints `1`. The specification rejects any
origin of a `var` parameter, `invalidOrigin`
([#888](https://github.com/pmatos/mojo-grimoire/issues/888)).
