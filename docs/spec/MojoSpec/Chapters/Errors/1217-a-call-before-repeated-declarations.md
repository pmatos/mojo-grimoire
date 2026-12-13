# A call before repeated declarations of a free function

```
def main():
    print(f())
    var b: Bool = 6

def f() -> Int:
    return 0

def f(i: Nope) -> Int:
    return 0
```

At the call, the compiler resolves both signatures and reports the
unknown type `Nope`, `unknownVariable`. If the second declaration
instead repeats the first exactly, it reports `duplicate`. In either
case the declarations do not form a supported overload set. The
specification resolves only the first signature at the call and
reports the conversion to `Bool`, `typeMismatch`
([#1217](https://github.com/pmatos/mojo-grimoire/issues/1217)).
