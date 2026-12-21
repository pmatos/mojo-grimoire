def show(a: Int32, b: Int32):
    print(a + b, a - b, a * b, -a, +a)


def main():
    show(2147483647, 1)
    show(-2147483648, -1)
    show(2147483647, 2147483647)
    show(-2147483648, -2147483648)
    show(100, 27)
    show(-7, 2)
    show(7, -2)
    show(-7, -2)
    show(-2147483648, 1)
