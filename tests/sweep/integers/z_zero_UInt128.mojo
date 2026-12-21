def show(a: UInt128, b: UInt128):
    print(a // b, a % b)


def main():
    show(7, 0)
    show(0, 0)
    show(340282366920938463463374607431768211455, 0)
