def show(a: Int8, b: Int8):
    print(a << b, a >> b)


def main():
    show(1, 7)
    show(1, 0)
    show(127, 1)
    show(127, 7)
    show(5, 3)
    show(96, 4)
    show(-1, 1)
    show(-128, 1)
    show(-128, 7)
    show(-96, 4)
    show(-1, 7)
