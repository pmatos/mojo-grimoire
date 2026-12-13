## Operator methods on Int and Bool values

```
def main():
    var x = 1
    print(x.__add__(1))
```

The compiler prints `2`, also for `x^.__add__(1)`. The specification
reports `unknownAttribute` for both calls. The same gap occurs for
`x.__lt__(2)` and, with `var b = True`, for `b.__eq__(False)`
([#1114](https://github.com/pmatos/mojo-grimoire/issues/1114)).
