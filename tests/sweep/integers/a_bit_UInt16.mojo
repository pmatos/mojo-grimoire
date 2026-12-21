def show(a: UInt16, b: UInt16):
    print(a & b, a | b, a ^ b, ~a)


def main():
    show(65535, 0)
    show(65535, 5)
    show(90, 15)
    show(0, 65535)
    show(170, 51)
