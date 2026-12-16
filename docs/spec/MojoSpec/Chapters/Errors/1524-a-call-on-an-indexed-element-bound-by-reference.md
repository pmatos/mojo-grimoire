# A call on an indexed element bound by reference

```
def main():
    var i = 0
    var xs = [1]
    ref x = xs[i]()
```

The compiler checks the call first. The element is an integer with no
`__call__` method, so the error is `missingMethod`. An unknown index
gives `unknownVariable`, and a Boolean index gives `noMatchingMethod`.
The specification reports `notAReference` in all three cases. This
also happens when `var xs: List[Int] = [1]` supplies the collection
([#1524](https://github.com/pmatos/mojo-grimoire/issues/1524)).
