def show(a: Int8, b: Int8):
    print(a // b, a % b)


def main():
    show(7, 2)
    show(-7, 2)
    show(7, -2)
    show(-7, -2)
    show(6, 3)
    show(-6, 3)
    show(-128, 1)
    show(127, -1)
    show(-128, 3)
    show(127, 127)
    show(0, -5)
    show(-1, 127)
