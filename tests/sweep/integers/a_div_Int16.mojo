def show(a: Int16, b: Int16):
    print(a // b, a % b)


def main():
    show(7, 2)
    show(-7, 2)
    show(7, -2)
    show(-7, -2)
    show(6, 3)
    show(-6, 3)
    show(-32768, 1)
    show(32767, -1)
    show(-32768, 3)
    show(32767, 32767)
    show(0, -5)
    show(-1, 32767)
