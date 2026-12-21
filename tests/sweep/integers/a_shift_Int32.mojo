def show(a: Int32, b: Int32):
    print(a << b, a >> b)


def main():
    show(1, 31)
    show(1, 0)
    show(2147483647, 1)
    show(2147483647, 31)
    show(5, 3)
    show(96, 4)
    show(-1, 1)
    show(-2147483648, 1)
    show(-2147483648, 31)
    show(-96, 4)
    show(-1, 31)
