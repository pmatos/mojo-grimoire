def show(a: UInt32, b: UInt32):
    print(a == b, a != b, a < b, a <= b, a > b, a >= b)


def main():
    show(0, 4294967295)
    show(4294967295, 0)
    show(5, 5)
    show(4294967295, 4294967295)
    show(127, 128)
