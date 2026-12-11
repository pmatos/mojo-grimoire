# A call that no overload fits, bound by ref

```
def f(ref x: Int, k: Int) -> ref [x] Int:
    return x

def f(ref x: Int, k: Bool) -> ref [x] Int:
    return x

def main():
    var a = 1
    ref r = f(a)
    print(r)
```

The compiler resolves the call before it asks whether the result is a
reference. So here it reports that no declaration fits, `noMatchingInit`,
and for an argument that has its own error it reports that error first.
The specification reports `notAReference` for a call that no overload
fits when it is bound by `ref`, or when it is returned from a function
that returns a reference. It reports `noMatchingInit` for the same call
anywhere else ([#887](https://github.com/pmatos/mojo-grimoire/issues/887)).
