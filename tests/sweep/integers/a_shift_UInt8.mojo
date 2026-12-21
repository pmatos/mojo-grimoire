def show(a: UInt8, b: UInt8):
    print(a << b, a >> b)


def main():
    show(1, 7)
    show(1, 0)
    show(255, 1)
    show(255, 7)
    show(5, 3)
    show(96, 4)
