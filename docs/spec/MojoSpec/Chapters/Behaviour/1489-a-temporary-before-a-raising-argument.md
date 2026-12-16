# A temporary before a raising argument

```
@fieldwise_init
struct Tag(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)

def consume(var first: Tag, second: Int):
    print("called", first.n, second)

def main():
    var r = range(0)
    try:
        consume(Tag(9), next(r))
    except err:
        print("caught", err)
    print("after")
```

The compiler destroys `Tag(9)` when the second argument raises. It
prints `drop 9`, then `caught StopIteration`, then `after`. The
specification omits the first line. This also happens without a
range when the second argument calls a function that raises, or
searches a list for an element that is absent
([#1489](https://github.com/pmatos/mojo-grimoire/issues/1489)).
