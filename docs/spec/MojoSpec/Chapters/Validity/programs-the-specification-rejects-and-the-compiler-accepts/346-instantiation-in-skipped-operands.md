## Instantiation in skipped operands

```
def main():
    print(False and ([1] != [[1, 2, 3]]))
```

The compiler prints `False`. Flow checks skip the right operand. They
also ignore a `break` under `if False:` and a `continue` after a
`while True:` with no reachable break. The specification still checks
the types of both operands and instantiates the comparison, so the
wrong-length literal gives `noMatchingInit`.

A wrong-length literal under `t and …`, with `t` a variable that holds
`False`, or in an `if` branch ruled out only by the value of a variable,
runs at `-O1` and above and is rejected at `-O0`, as in D-0014. With a
literal `False` on the left of `and` or `True` on the left of `or`, the
program runs at both levels. The specification rejects these cases
pending clarification from Modular
([#346](https://github.com/pmatos/mojo-grimoire/issues/346)).
