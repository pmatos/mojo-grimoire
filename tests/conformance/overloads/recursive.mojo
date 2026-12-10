def f(n: Int) -> Int:
    if n <= 0:
        return 0
    return n + f(n - 1)


def f(b: Bool) -> Int:
    if b:
        return f(3)
    return f(1)


def main():
    print(f(True), f(False), f(4))
