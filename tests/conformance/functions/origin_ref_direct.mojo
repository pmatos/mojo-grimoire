def inc(x: Int) -> Int:
    return x + 1


def use(ref g: def(Int) thin -> Int) -> ref [g] def(Int) thin -> Int:
    return g


def main():
    var g: def(Int) thin -> Int = inc
    print(1)
