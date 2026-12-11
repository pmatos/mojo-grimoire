## Errors in code that never runs

```
def bad() -> Int:
    var k: Int = [1, 2]
    return k

def main():
    var x: Int
    if False:
        print(x)
    print(1)
```

The compiler reports an error of instantiation only in a function that
`main` instantiates, and, at any optimization level, not in code of it
after a `return` or under `if False:`. It reports no use of an uninitialized
value in code that cannot run either; it prints `1`. The specification rejects `bad` as
`noMatchingInit`, and the read of `x` as `uninitializedUse`
([#264](https://github.com/pmatos/mojo-grimoire/issues/264); the second
waits for a ruling, [#265](https://github.com/pmatos/mojo-grimoire/issues/265)).
A wrong-length literal under `t and …`, with `t` a variable that holds
`False`, or in an `if` branch whose condition is false only when the
program runs, runs at `-O1` and above and is rejected at `-O0`, as in
D-0014; the specification rejects it, and a ruling is pending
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
specification tests no constant: it rejects the read of `x` as
`uninitializedUse`, and the `break` under `if False:` as `notInLoop`
([#346](https://github.com/pmatos/mojo-grimoire/issues/346)). A `break`
or a `continue` after a `return` is code that cannot run in both.
