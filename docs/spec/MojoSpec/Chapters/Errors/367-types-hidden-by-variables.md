# Types hidden by variables

```
def count(mut ys: List[Bool]) -> Int:
    return len(ys)

def main():
    var Bool = 1
    print(count(List[Bool]()))
```

The compiler reports the hidden type first, `valueAsType`; the
specification reports the temporary passed `mut`, `immutablePlace`
([#367](https://github.com/pmatos/mojo-grimoire/issues/367)).
