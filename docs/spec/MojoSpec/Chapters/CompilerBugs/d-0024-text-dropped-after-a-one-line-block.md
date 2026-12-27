# Text dropped after a one-line block (D-0024, provisional)

```
def main():
    var a = 1
    var b = 2
    var sum = 0
    if a < b: sum = a b
    if a > b: print("greater") else: print("not greater")
    if a < b: print("one")
        print("two")
    print(sum)
```

When the body of an `if`, `elif`, `else`, `comptime if`, `try`, `except`,
`case`, `guard … else` or nested `def` stands on the line of its colon, the compiler
drops what follows the body's last complete statement, on that line and on lines
indented further, without an error. Here it prints `one` and `1`: it loses the `b` of `a b`, the
`else` and `print("two")`. After a one-line `while`, `for` or `with` it rejects the same
text: "statements must start at the beginning of a line", or "statement
indentation must match the rest of the block; adjust to align" for a deeper
line. The specification rejects the program
([#930](https://github.com/pmatos/mojo-grimoire/issues/930),
[#1600](https://github.com/pmatos/mojo-grimoire/issues/1600)).
