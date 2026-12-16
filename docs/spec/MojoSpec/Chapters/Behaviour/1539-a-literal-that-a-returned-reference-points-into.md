# A literal that a returned reference points into

```
def first(a: List[Int], b: Int) -> ref[a] List[Int]:
    return a

def main():
    var k = 1
    print(first([k, 8], bump(k)))   # bump adds 1 to k
```

The compiler builds the literal once `bump` has returned, and prints
`[2, 8]`. The specification builds it first, and prints `[1, 8]`. A
subscript read late in the same position gets stuck when a later argument
uses last what its index reads
([#1539](https://github.com/pmatos/mojo-grimoire/issues/1539)).
