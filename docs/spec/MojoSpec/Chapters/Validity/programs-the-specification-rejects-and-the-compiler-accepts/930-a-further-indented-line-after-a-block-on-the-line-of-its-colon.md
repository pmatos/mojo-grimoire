## A further-indented line after a block on the line of its `:`

```
def main():
    if True: print(1)
        print(2)
    print(3)
```

The compiler accepts a line indented further than the block before it
when that block stands on the line of its `:`, and never runs it; here it
prints `1` and `3`. The specification rejects the program. A ruling is
pending on whether the compiler has a bug here
([#930](https://github.com/pmatos/mojo-grimoire/issues/930)).
