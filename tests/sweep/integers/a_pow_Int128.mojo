def show(a: Int128, b: Int128):
    print(a ** b)


def main():
    show(2, 7)
    show(2, 127)
    show(2, 128)
    show(3, 5)
    show(0, 0)
    show(5, 0)
    show(1, 170141183460469231731687303715884105727)
    show(170141183460469231731687303715884105727, 2)
    show(7, 1)
    show(-2, 7)
    show(-1, 5)
    show(-1, 6)
    show(-3, 3)
