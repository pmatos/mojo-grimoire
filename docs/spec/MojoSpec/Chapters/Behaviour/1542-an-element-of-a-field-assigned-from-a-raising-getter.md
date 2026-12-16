# An element of a field assigned from a raising getter

```
def main():
    var w = W(1)        # __getitem__ raises, and W has a setter
    var p = P([C(1)])
    try:
        p.a[0] = w[0]
    except err:
        print("caught", err)
```

The compiler destroys `p` and runs the handler. The specification has
taken `p` apart for the assignment, and is stuck when it destroys it
([#1542](https://github.com/pmatos/mojo-grimoire/issues/1542)).
