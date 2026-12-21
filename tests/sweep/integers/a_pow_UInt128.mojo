def show(a: UInt128, b: UInt128):
    print(a ** b)


def main():
    show(2, 7)
    show(2, 127)
    show(2, 128)
    show(3, 5)
    show(0, 0)
    show(5, 0)
    show(1, 340282366920938463463374607431768211455)
    show(340282366920938463463374607431768211455, 2)
    show(7, 1)
