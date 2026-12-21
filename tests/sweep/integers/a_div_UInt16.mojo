def show(a: UInt16, b: UInt16):
    print(a // b, a % b)


def main():
    show(7, 2)
    show(6, 3)
    show(65535, 3)
    show(0, 5)
    show(65535, 65535)
    show(5, 9)
    show(65535, 1)
