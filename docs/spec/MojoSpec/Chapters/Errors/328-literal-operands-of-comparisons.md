# Literal operands of comparisons

```
def ga() -> Array[Int, 2]:
    return [1, 2]

def main():
    var x = 1
    print([[x, 0, x], [1, 1]] >= ga())
```

The compiler converts a literal operand of a comparison to the other
operand's type. A left literal that holds an inner literal of the wrong
length where an `Int` is expected fails SIMD's constraint there:
`noMatchingInit`. The specification reports `typeMismatch`, or
`invalidType` for an inner literal of empty literals
([#328](https://github.com/pmatos/mojo-grimoire/issues/328)).
