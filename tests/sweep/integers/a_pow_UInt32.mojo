def show(a: UInt32, b: UInt32):
    print(a ** b)


def main():
    show(2, 7)
    show(2, 31)
    show(2, 32)
    show(3, 5)
    show(0, 0)
    show(5, 0)
    show(1, 4294967295)
    show(4294967295, 2)
    show(7, 1)
