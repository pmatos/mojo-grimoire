def show(a: UInt16, b: UInt16):
    print(a + b, a - b, a * b, -a, +a)


def main():
    show(65535, 1)
    show(0, 1)
    show(65535, 65535)
    show(65535, 2)
    show(100, 27)
    show(7, 2)
    show(5, 9)
