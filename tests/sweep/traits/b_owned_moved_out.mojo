def keep[T: Writable & Movable](var x: T) -> T:
    return x^


def use[T: Writable & Movable](var x: T):
    var y = keep(x^)
    print(1)


def main():
    use(3)
