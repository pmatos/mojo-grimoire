def inc(x: Int) -> Int:
    print("inc")
    return x + 1


def dbl(x: Int) -> Int:
    print("dbl")
    return x * 2


def change(mut h: def(Int) thin -> Int) -> Int:
    h = dbl
    return 10


def main():
    var g: def(Int) thin -> Int = inc
    print(g(change(g)))
