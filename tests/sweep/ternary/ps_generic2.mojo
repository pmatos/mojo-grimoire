def pick[X: ImplicitlyCopyable & Movable](c: Bool, a: X, b: X) -> X:
    return a if c else b


def main():
    print(pick(True, 1, 2), pick(False, String("a"), String("b")))
