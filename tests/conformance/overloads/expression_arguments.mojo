def f(k: Int) -> Int:
    return 1


def f(k: Bool) -> Int:
    return 2


def main():
    print(f(1 + 2), f(1 < 2), f(not True))
