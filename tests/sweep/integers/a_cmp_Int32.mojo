def show(a: Int32, b: Int32):
    print(a == b, a != b, a < b, a <= b, a > b, a >= b)


def main():
    show(-2147483648, 2147483647)
    show(2147483647, -2147483648)
    show(-1, 0)
    show(5, 5)
    show(-2147483648, -2147483648)
