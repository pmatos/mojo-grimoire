def inc(x: Int) -> Int:
    return x + 1


def dec(x: Int) -> Int:
    return x - 1


def invoke(g: def(Int) thin raises -> Int) raises -> Int:
    return g(1)


def main() raises:
    print(invoke(inc))
