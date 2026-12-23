## A test of a number in a program with dead code

```
def main():
    var n = 3
    if True:
        print("a")
    else:
        print(n)
    if n:
        print("b")
```

The compiler drops the branch that a constant test rules out, and prints `a`
and `b`. In a program with such a test, the specification rejects every test
of a value other than a `Bool` as `typeMismatch`, here the one of `n`. The
same holds for `not n` or `n or 5`, for a list, and after a `while True:`
loop that a `break` ends
([#346](https://github.com/pmatos/mojo-grimoire/issues/346)).
