## Free functions named for operators

```
def __pow__(x: Int):
    pass

def main():
    print(1)
```

The compiler requires a method for `__pow__`, `__truediv__` and
`__add__`. The specification accepts this free function and prints `1`
([#1174](https://github.com/pmatos/mojo-grimoire/issues/1174)).
