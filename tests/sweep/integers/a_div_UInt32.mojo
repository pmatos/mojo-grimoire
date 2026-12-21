def show(a: UInt32, b: UInt32):
    print(a // b, a % b)


def main():
    show(7, 2)
    show(6, 3)
    show(4294967295, 3)
    show(0, 5)
    show(4294967295, 4294967295)
    show(5, 9)
    show(4294967295, 1)
