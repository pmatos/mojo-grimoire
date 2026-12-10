def f(ref x: Int) -> Int:
    return 1


def f(x: Bool) -> Int:
    return 2


def main():
    var a = 4
    print(f(a), f(a + 1), f(True))
