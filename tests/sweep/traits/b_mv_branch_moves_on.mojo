def use[T: Writable & Movable](var x: T, c: Bool) -> T:
    if c:
        var y = x^
        return y^
    return x^


def main():
    print(use(5, True))
