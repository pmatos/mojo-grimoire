def show(a: UInt16, b: UInt16):
    print(a == b, a != b, a < b, a <= b, a > b, a >= b)


def main():
    show(0, 65535)
    show(65535, 0)
    show(5, 5)
    show(65535, 65535)
    show(127, 128)
