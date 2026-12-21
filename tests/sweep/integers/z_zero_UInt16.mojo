def show(a: UInt16, b: UInt16):
    print(a // b, a % b)


def main():
    show(7, 0)
    show(0, 0)
    show(65535, 0)
