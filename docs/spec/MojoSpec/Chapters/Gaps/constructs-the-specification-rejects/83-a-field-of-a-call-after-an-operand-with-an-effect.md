## A field of a call that cannot run first in its statement

With `same(ref p: P) -> ref[p] P` and `arg(x: Int) -> Int`:

```
def main():
    var p = P(1)
    print(arg(2), same(p).a)
    while same(p).a < 3:
        p.a += 1
```

The compiler reads a field, an element or a method of a call that returns a
reference wherever the call stands. The specification reads it only where the
call can run before the rest of its statement without a change in behaviour.
It rejects one that follows a call, an operator, a transfer or a subscript in
the same statement, one in the right operand of `and` or `or`, and one in the
condition of a `while`. A field of a source variable can also fail before
the call. An integer literal index in an assignment target is safe to
cross, but a computed one can be read before the assigned value
([#83](https://github.com/pmatos/mojo-grimoire/issues/83)).
