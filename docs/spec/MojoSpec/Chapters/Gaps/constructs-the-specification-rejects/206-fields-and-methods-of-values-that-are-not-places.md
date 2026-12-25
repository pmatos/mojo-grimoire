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
setter, with several indices too, as in `m[i, j].n`. A subscript whose keywords
are evaluated in another order than the parameters, as in `m[j=f(), i=g()].n`,
has no members in the specification
([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)).
