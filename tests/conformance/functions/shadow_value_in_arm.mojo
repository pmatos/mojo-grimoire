def inc(x: Int) -> Int:
    return x + 1


def dec(x: Int) -> Int:
    return x - 1


def main():
    var g = inc
    if True:
        var g = dec
        print(g(4))
    print(g(4))
