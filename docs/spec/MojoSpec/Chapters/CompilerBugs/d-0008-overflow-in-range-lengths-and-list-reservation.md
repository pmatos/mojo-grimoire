# Overflow in range lengths and list reservation (D-0008, provisional)

```
def main():
    print(List[Int](range(-1, 9223372036854775807, 9223372036854775807)))
```

The compiler aborts while it reserves the list's size, which overflows.
The specification builds the list, `[-1, 9223372036854775806]`.

The same overflow can give a wrong count directly.

```
def main() raises:
    var r = range(-9223372036854775808, 9223372036854775807, 9223372036854775807)
    print(len(r), r.__len__())
    for i in range(3):
        print(next(r))
        print(len(r), r.__len__())
```

The three values are `Int.MIN`, −1 and `Int.MAX - 1`. The compiler
reports lengths 1, −1, 1, 0 for both calls. The specification gives
3, 2, 1, 0. For `range(Int.MAX, Int.MIN, -2)`, after the first and
second steps the compiler gives 2 and 3. The specification gives
`Int.MAX` and `Int.MAX - 1`.

A range over a narrower type overflows sooner. For
`range(Int8(-128), Int8(127))` the compiler gives the length −1, and
aborts while it builds a `List[Int8]` from the range. The specification
gives 255 and the list.

The [ruling](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7764005689)
requires the exact remaining count whenever it fits in `Int`, even for
narrower element types. A request above that limit remains open in
[#239](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7764701447).
