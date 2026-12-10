# An origin before a later function's signature

```
def f(a: Int) -> ref [a] Int:
    g(1)
    return a

def g(x: Nope):
    pass

def main():
    print(1)
```

The compiler resolves `f`'s signature, its origin included, before `f`'s
body, and reports "value of type 'Int' doesn't have a memory origin in
origin specifier", `escapingReference`. The specification counts `g`,
which `f`'s body calls, among the declarations that may be resolved
before `f`, holds the origin's error back, and reports `g`'s parameter
of no type, `unknownVariable`
([#225](https://github.com/pmatos/mojo-grimoire/issues/225)).
