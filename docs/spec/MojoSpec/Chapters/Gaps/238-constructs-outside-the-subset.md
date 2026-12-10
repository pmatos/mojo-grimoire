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
- Overloads of `print`, `len` or `range`, of an initializer, or of a
  method that an operator, a subscript, a test, a call of a value or a
  copy calls, and overloads that a call names ambiguously, which Mojo
  rejects as "ambiguous call to 'f'", also when an argument has an error
  of its own, which the compiler reports first
  ([#417](https://github.com/pmatos/mojo-grimoire/issues/417),
  [#761](https://github.com/pmatos/mojo-grimoire/issues/761)). Overloads
  of a free function, and of a method called by its name, are not
  outside the subset. Nor is one `__init__` of a `@fieldwise_init` struct
  beside the initializer it synthesizes: the `__init__` the program
  declares stands alone, so a construction that only the synthesized
  one fits is rejected, where the compiler runs it.
