## A declaration named `Self`

```
def Self() -> Int:
    return 1

def main():
    print(2)
```

The compiler rejects a function, a parameter, a field, a struct or a `ref`
binding named `Self`: here "'Self' cannot be used as a function name in this
context". The specification rejects a use of the name outside a struct, but not
the declaration, and prints `2` here
([#1000](https://github.com/pmatos/mojo-grimoire/issues/1000)).
