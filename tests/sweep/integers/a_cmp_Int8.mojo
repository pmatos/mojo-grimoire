def show(a: Int8, b: Int8):
    print(a == b, a != b, a < b, a <= b, a > b, a >= b)


def main():
    show(-128, 127)
    show(127, -128)
    show(-1, 0)
    show(5, 5)
    show(-128, -128)
