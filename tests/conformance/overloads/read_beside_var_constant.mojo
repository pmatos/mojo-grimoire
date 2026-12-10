def f(x: Int) -> Int:
    return 1


def f(var x: Int) -> Int:
    return 2


def g(x: Bool) -> Int:
    return 3


def g(var x: Bool) -> Int:
    return 4


def main():
    print(f(3 + 4), f(-3), f(3 * 2 - 1), g(not True), g(1 == 2), g(True))
