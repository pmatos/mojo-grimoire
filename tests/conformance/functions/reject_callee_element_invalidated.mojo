def inc(x: Int) -> Int:
    return x + 1


def dbl(x: Int) -> Int:
    return x * 2


def change(mut fs: List[def(Int) thin -> Int]) -> Int:
    fs[0] = dbl
    return 10


def main():
    var fs: List[def(Int) thin -> Int] = [inc]
    print(fs[0](change(fs)))
