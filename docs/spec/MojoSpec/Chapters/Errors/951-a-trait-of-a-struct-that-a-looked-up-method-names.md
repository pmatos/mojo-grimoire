# A trait of a struct that a looked-up method names

```
def f(r: R):
    r.m(1)
    var y: Bool = 1


struct R:
    var x: Int

    def m(self, s: S):
        pass


struct S(Nope):
    var x: Int


def main():
    pass
```

The compiler resolves a method's signature where a body first looks the
method up, and checks there the conformances of the structs it names: it
reports `S`'s unknown trait, `unknownVariable` at `S`, before the rest of
the body. The specification reports the body's `typeMismatch` first
([#951](https://github.com/pmatos/mojo-grimoire/issues/951)).
