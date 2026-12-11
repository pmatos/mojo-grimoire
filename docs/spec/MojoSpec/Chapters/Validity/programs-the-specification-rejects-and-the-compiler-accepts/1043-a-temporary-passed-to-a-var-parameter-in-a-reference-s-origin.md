## A temporary passed to a `var` parameter in a reference's origin

```
def f(var a: List[Int]) -> ref [a] List[Int]:
    return a

def main():
    var xs: List[Int] = [1, 2]
    f(xs.copy())
    print(len(xs))
```

The compiler accepts a call that passes a temporary to a `var` parameter
that the reference's origin names, when the reference is never read: a
call statement, or a `ref` binding with no later use. It destroys the
temporary as the callee returns, and the program prints `2`. A read of
the reference is `uninitializedUse`. The specification rejects every
such call as `uninitializedUse`
([#1043](https://github.com/pmatos/mojo-grimoire/issues/1043)).
