def inc(x: Int) -> Int:
    return x + 1


def use(mut g: def(Int) thin -> Int) -> ref [g] def(Int) thin -> Int:
    return g


def main():
    var g: def(Int) thin -> Int = inc
    print(1)
