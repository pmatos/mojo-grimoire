# A further-indented line after a one-line `if`, `elif` or `else` (D-0024, provisional)

```
def main():
    if True: print(1)
        print(2)
    print(3)
```

The compiler accepts a line indented further than a one-line `if`, `elif`
or `else` block before it, and never parses, checks or runs it; here it prints
`1` and `3`. After a one-line `while` or `for` it rejects the same line:
"statement indentation must match the rest of the block; adjust to
align". The specification rejects the program
([#930](https://github.com/pmatos/mojo-grimoire/issues/930)).
