def use[T: Writable & Movable](var x: T, c: Bool) -> Int:
    if c:
        var y = x^
        return 1
    return 2


def main():
    print(use(5, True))
