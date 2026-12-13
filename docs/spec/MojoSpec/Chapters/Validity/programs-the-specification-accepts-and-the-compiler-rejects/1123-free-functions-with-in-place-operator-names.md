## Free functions with in-place operator names

```
def __iadd__(a: Int, b: Int) -> Int:
    return 1

def main():
    print(1)
```

The compiler rejects this result even though `__iadd__` is a free
function. The specification checks the result only on methods, so
this program prints `1` ([#1123](https://github.com/pmatos/mojo-grimoire/issues/1123)).
