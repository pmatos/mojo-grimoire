def show(a: Int64, b: Int64):
    print(a << b, a >> b)


def main():
    show(1, 63)
    show(1, 0)
    show(9223372036854775807, 1)
    show(9223372036854775807, 63)
    show(5, 3)
    show(96, 4)
    show(-1, 1)
    show(-9223372036854775808, 1)
    show(-9223372036854775808, 63)
    show(-96, 4)
    show(-1, 63)
