def g(x: Int) -> Int:
    return x


def f(x: Int) -> Int:
    return 1


def f(var x: Int) -> Int:
    return 2


def main():
    ref r = f(g(1, 2))
    print(r)
