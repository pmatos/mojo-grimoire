def show(a: Int8, b: Int8):
    print(a + b, a - b, a * b, -a, +a)


def main():
    show(127, 1)
    show(-128, -1)
    show(127, 127)
    show(-128, -128)
    show(100, 27)
    show(-7, 2)
    show(7, -2)
    show(-7, -2)
    show(-128, 1)
