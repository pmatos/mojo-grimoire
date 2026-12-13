## Errors in code that never runs

```
def main():
    var x: Int
    if False:
        print(x)
    print(1)
```

The compiler reports no use of an uninitialized value in code that
cannot run. It prints `1`. The specification rejects the read of `x` as
`uninitializedUse`
([#265](https://github.com/pmatos/mojo-grimoire/issues/265)).

A wrong-length literal under `t and …`, with `t` a variable that holds
`False`, or in an `if` branch ruled out only by the value of a variable,
runs at `-O1` and above and is rejected at `-O0`, as in D-0014. With a
literal `False` on the left of `and` or `True` on the left of `or`, the
program runs at both levels. The specification rejects these cases
pending clarification from Modular
([#346](https://github.com/pmatos/mojo-grimoire/issues/346)).

```
def main():
    var x: Int
    while True:
        x = 5
        break
    print(x)
    if False:
        break
```

Nor does the compiler report a `break` or a `continue` outside any loop
in code that a constant test makes dead: under `if False:`, after
`if True: return`, or after a `while True:` with no `break`. It takes a
`while True:` loop to end only at a `break`, so `x` above is
initialized after the loop, and the program prints `5`. The
specification ignores constant tests for these checks. It rejects the
read of `x` as `uninitializedUse`, and the `break` under `if False:` as
`notInLoop`
([#346](https://github.com/pmatos/mojo-grimoire/issues/346)). A `break`
or a `continue` after a `return` is code that cannot run in both.
