def use[T: Writable & Movable](var x: T, c: Bool):
    var y = x^
    print(1)
    var z = y^
    print(2)


def main():
    use(5, True)
