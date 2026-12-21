def show(a: UInt, b: UInt):
    print(a // b, a % b)


def main():
    show(7, 0)
    show(0, 0)
    show(18446744073709551615, 0)
