## Members of what a builtin function gives

```
def main():
    print(iter(range(3)).__len__())
```

The compiler prints `3`. It reads a field or an element, or calls a method,
of any value, such as the result of an operator or of a call that returns a
value, and the specification does too: the value is held in a temporary
whose members are places
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)). Two uses of
such a member stay outside the specification: a `for ref` loop over it; and
any member of what `iter` gives for a range, or of a copy of a range
([#206](https://github.com/pmatos/mojo-grimoire/issues/206)). A member of
what a struct's getter gives is read in the same way, and changed through its
setter, with several indices too, as in `m[i, j].n`.
