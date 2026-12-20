def use[T: Writable & Movable](var x: T, c: Bool) -> T:
    if c:
        return x^
    print(1)
    return x^


def main():
    print(use(5, True))
