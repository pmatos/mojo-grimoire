def inc(x: Int) -> Int:
    return x + 1


def dbl(x: Int) -> Int:
    return x * 2


def main() raises:
    var h: def(var Int) thin raises -> Int = inc
    print(h(1))
    h = dbl
    print(h(1))
