def inc(x: Int) -> Int:
    return x + 1


def dec(x: Int) -> Int:
    return x - 1


def select(ref g: def(Int) thin -> Int) -> ref[g] def(Int) thin -> Int:
    return g


def main():
    var f = inc
    print(select(f)(7))
