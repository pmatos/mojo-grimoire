def show(a: UInt32, b: UInt32):
    print(a << b, a >> b)


def main():
    show(1, 31)
    show(1, 0)
    show(4294967295, 1)
    show(4294967295, 31)
    show(5, 3)
    show(96, 4)
