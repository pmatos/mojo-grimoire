def show(a: Int8, b: Int8, n: Int, m: Int):
    print(a / b, n / m)


def main():
    show(7, 2, 7, 2)
    show(-7, 2, -7, 2)
    show(7, -2, 7, -2)
    show(-7, -2, -7, -2)
    show(-128, 3, -9223372036854775808, 3)
