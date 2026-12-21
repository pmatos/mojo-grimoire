def show(a: Int16, b: Int16):
    print(a + b, a - b, a * b, -a, +a)


def main():
    show(32767, 1)
    show(-32768, -1)
    show(32767, 32767)
    show(-32768, -32768)
    show(100, 27)
    show(-7, 2)
    show(7, -2)
    show(-7, -2)
    show(-32768, 1)
