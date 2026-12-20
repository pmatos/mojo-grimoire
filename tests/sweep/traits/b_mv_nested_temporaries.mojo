def keep[T: Writable & Movable](var x: T) -> T:
    return x^


def use[T: Writable & Movable](var x: T) -> T:
    return keep(keep(x^))


def main():
    print(use(3))
