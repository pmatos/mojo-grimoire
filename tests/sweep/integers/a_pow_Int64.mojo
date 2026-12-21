def show(a: Int64, b: Int64):
    print(a ** b)


def main():
    show(2, 7)
    show(2, 63)
    show(2, 64)
    show(3, 5)
    show(0, 0)
    show(5, 0)
    show(1, 9223372036854775807)
    show(9223372036854775807, 2)
    show(7, 1)
    show(-2, 7)
    show(-1, 5)
    show(-1, 6)
    show(-3, 3)
