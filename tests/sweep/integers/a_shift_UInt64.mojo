def show(a: UInt64, b: UInt64):
    print(a << b, a >> b)


def main():
    show(1, 63)
    show(1, 0)
    show(18446744073709551615, 1)
    show(18446744073709551615, 63)
    show(5, 3)
    show(96, 4)
