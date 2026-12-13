def f() -> Int:
    return 1


def inc(x: Int) -> Int:
    return x + 1


def neg(y: Int) -> Int:
    return -y


def boom(x: Int) raises -> Int:
    return x


def main():
    var fs: List[def(Int) thin -> Int] = [inc, neg]
    print(fs[1](1))
