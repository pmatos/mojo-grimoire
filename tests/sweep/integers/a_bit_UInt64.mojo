def show(a: UInt64, b: UInt64):
    print(a & b, a | b, a ^ b, ~a)


def main():
    show(18446744073709551615, 0)
    show(18446744073709551615, 5)
    show(90, 15)
    show(0, 18446744073709551615)
    show(170, 51)
