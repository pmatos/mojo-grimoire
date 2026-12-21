def show(a: UInt64, b: UInt64):
    print(a + b, a - b, a * b, -a, +a)


def main():
    show(18446744073709551615, 1)
    show(0, 1)
    show(18446744073709551615, 18446744073709551615)
    show(18446744073709551615, 2)
    show(100, 27)
    show(7, 2)
    show(5, 9)
