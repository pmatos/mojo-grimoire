def show(a: UInt, b: UInt):
    print(a // b, a % b)


def main():
    show(7, 2)
    show(6, 3)
    show(18446744073709551615, 3)
    show(0, 5)
    show(18446744073709551615, 18446744073709551615)
    show(5, 9)
    show(18446744073709551615, 1)
