def inc(x: Int) -> Int:
    return x + 1


def use(ref g: def(Int) thin -> Int) -> ref [g] def(Int) thin -> Int:
    return g


def main():
    var g: def(Int) thin -> Int = inc
    ref y = use(g)
    print(y(1))
