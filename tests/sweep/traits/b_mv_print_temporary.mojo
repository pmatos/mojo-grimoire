def keep[T: Writable & Movable](var x: T) -> T:
    return x^


def use[T: Writable & Movable](var x: T):
    print(keep(x^))


def main():
    use(3)
