def show(a: UInt16, b: UInt16):
    print(a << b, a >> b)


def main():
    show(1, 15)
    show(1, 0)
    show(65535, 1)
    show(65535, 15)
    show(5, 3)
    show(96, 4)
