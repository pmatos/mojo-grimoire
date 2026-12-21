def show(a: UInt32, b: UInt32):
    print(a // b, a % b)


def main():
    show(7, 0)
    show(0, 0)
    show(4294967295, 0)
