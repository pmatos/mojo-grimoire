def f() -> Int:
    return 1


def inc(x: Int) -> Int:
    return x + 1


def neg(y: Int) -> Int:
    return -y


def boom(x: Int) raises -> Int:
    return x


def main():
    var fs = [inc, inc]
    print(fs[1](2))
