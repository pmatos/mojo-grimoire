## Transfers out of a part of a value

With `H` a struct with a field `t` of a struct type, and `mkh` a function
that returns an `H`:

```
def main():
    var y = mkh(1).t^
```

The compiler reads a field or an element, or calls a method, of any value,
such as the result of an operator or of a call that returns a value, and
the specification does too: the value is held in a temporary whose members
are places ([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)).
Three uses of such a member stay outside the specification: a transfer `^`
out of it, which the compiler rejects as `partiallyDestroyed` for a
destination that owns it and reads as a borrow otherwise; a `for ref` loop
over it; and any member of what `len`, `range`, `iter`, `next` or a
function value gives, or of a copy of a range
([#206](https://github.com/pmatos/mojo-grimoire/issues/206)). A member of
what a struct's getter gives is read in the same way. When the struct has a
setter too, changing such a member, as in `s[i].n = 3`, is rejected as
`immutablePlace` or `notAList`, where the compiler changes a copy of `s[i]`
and stores it back
([#1599](https://github.com/pmatos/mojo-grimoire/issues/1599)).
