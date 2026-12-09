## Operators on lists

```
def main():
    var xs: List[Int] = [5, 6]
    xs *= 2
    print(len(xs))
```

The compiler repeats and concatenates lists with `*` and `+`; the
specification has neither
([#188](https://github.com/pmatos/mojo-grimoire/issues/188)).
