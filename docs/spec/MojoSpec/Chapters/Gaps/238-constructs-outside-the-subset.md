# Constructs outside the subset

The specification recognizes these constructs and marks a program that
holds one as outside the subset, without rejecting it.

```
def main():
    var r = range(3)        # range outside List[T](…)
    var s = "hello"         # a string literal outside print
    var i = 0
    while True:
        if i > 2:
            break           # break and continue
        i += 1
```

- A string literal anywhere but as an argument of `print`
  ([#238](https://github.com/pmatos/mojo-grimoire/issues/238)).
- A call of `range` anywhere but as the one argument of `List[T](…)`
  ([#239](https://github.com/pmatos/mojo-grimoire/issues/239)).
- `break` and `continue`
  ([#276](https://github.com/pmatos/mojo-grimoire/issues/276)).
- A function used as a value
  ([#418](https://github.com/pmatos/mojo-grimoire/issues/418)).
- Two functions, or two methods of one struct, that Mojo takes as overloads
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417)).
