def show(a: UInt32, b: UInt32):
    print(a + b, a - b, a * b, -a, +a)


def main():
    show(4294967295, 1)
    show(0, 1)
    show(4294967295, 4294967295)
    show(4294967295, 2)
    show(100, 27)
    show(7, 2)
    show(5, 9)
