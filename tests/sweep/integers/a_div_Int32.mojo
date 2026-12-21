def show(a: Int32, b: Int32):
    print(a // b, a % b)


def main():
    show(7, 2)
    show(-7, 2)
    show(7, -2)
    show(-7, -2)
    show(6, 3)
    show(-6, 3)
    show(-2147483648, 1)
    show(2147483647, -1)
    show(-2147483648, 3)
    show(2147483647, 2147483647)
    show(0, -5)
    show(-1, 2147483647)
