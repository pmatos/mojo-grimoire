# Names that are not declared

```
def main():
    var u: Int = nope()
```

The compiler reports a function that names no declaration as an unknown
declaration, `unknownVariable`. The specification reports `unknownFunction`
for the call ([#126](https://github.com/pmatos/mojo-grimoire/issues/126)). An origin
that names no declaration is `unknownVariable` in the compiler too, where
the specification reports `invalidOrigin`
([#440](https://github.com/pmatos/mojo-grimoire/issues/440)).
