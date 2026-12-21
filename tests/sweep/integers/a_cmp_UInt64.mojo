def show(a: UInt64, b: UInt64):
    print(a == b, a != b, a < b, a <= b, a > b, a >= b)


def main():
    show(0, 18446744073709551615)
    show(18446744073709551615, 0)
    show(5, 5)
    show(18446744073709551615, 18446744073709551615)
    show(127, 128)
