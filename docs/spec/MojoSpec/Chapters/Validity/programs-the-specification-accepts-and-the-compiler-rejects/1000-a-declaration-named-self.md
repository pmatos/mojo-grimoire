## A declaration named `Self`

```
def main():
    var Self = 1
    print(Self)
```

The compiler rejects a variable, a `ref` binding, a parameter, a field, a
function or a struct named `Self`: here "'Self' type may only be used
inside a struct, trait, or extension", `unknownVariable`. The specification
declares the variable, and prints `1` here
([#1000](https://github.com/pmatos/mojo-grimoire/issues/1000)).
