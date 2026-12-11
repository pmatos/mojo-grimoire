## A destructor that declares raises

```
struct S:
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def __del__(deinit self) raises:
        print("del")

def main():
    var s = S(1)
    print(s.v)
```

The compiler rejects a destructor that declares `raises`: "destructor must
not declare 'raises'; resources must be released unconditionally". The
specification accepts it, and prints `1` and `del`
([#976](https://github.com/pmatos/mojo-grimoire/issues/976)).
