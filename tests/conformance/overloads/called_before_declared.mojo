def g(k: Int) -> Int:
    return f(k) + f(k == 0)


def f(k: Int) -> Int:
    return 10


def f(k: Bool) -> Int:
    return 1


def main():
    print(g(0), g(5))
