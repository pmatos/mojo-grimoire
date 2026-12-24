## Members of what a builtin function gives

```
def main():
    print(range(3).__len__())
```

The compiler prints `3`. It reads a field or an element, or calls a method,
of any value, such as the result of an operator or of a call that returns a
value, and the specification does too: the value is held in a temporary
whose members are places
([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)). Two uses of
such a member stay outside the specification: a `for ref` loop over it; and
any member of what `len`, `range`, `iter`, `next` or a function value gives,
or of a copy of a range
([#206](https://github.com/pmatos/mojo-grimoire/issues/206)). A member of
what a struct's getter gives is read in the same way, and changed through its
setter. A subscript with several indices or a keyword has no members in the
specification, `m[i, j].n` included
([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)).
