def show(a: UInt16, b: UInt16):
    print(a ** b)


def main():
    show(2, 7)
    show(2, 15)
    show(2, 16)
    show(3, 5)
    show(0, 0)
    show(5, 0)
    show(1, 65535)
    show(65535, 2)
    show(7, 1)
