## A list element built through a `ref` parameter

```
def pick(ref a: List[List[Int]], ref b: List[Int]) -> ref [a, b] List[Int]:
    return b

def f(mut xss: List[List[Int]], ref ys: List[Int]):
    xss[0] = List[Int](pick(xss, ys))

def main():
    var xss: List[List[Int]] = [[1], [2]]
    var ys: List[Int] = [5]
    f(xss, ys)
    print(xss)
```

The compiler counts a reference with a `ref` parameter among its origins
as passed mutably, so building a result into an element of `xss` from a
reference that may point into `xss` is `argumentExclusivity`. The
specification prints `[[5], [2]]`
([#139](https://github.com/pmatos/mojo-grimoire/issues/139)).
