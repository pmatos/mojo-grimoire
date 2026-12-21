def show(a: UInt64, b: UInt64):
    print(a ** b)


def main():
    show(2, 7)
    show(2, 63)
    show(2, 64)
    show(3, 5)
    show(0, 0)
    show(5, 0)
    show(1, 18446744073709551615)
    show(18446744073709551615, 2)
    show(7, 1)
