def show(a: Int16, b: Int16):
    print(a << b, a >> b)


def main():
    show(1, 15)
    show(1, 0)
    show(32767, 1)
    show(32767, 15)
    show(5, 3)
    show(96, 4)
    show(-1, 1)
    show(-32768, 1)
    show(-32768, 15)
    show(-96, 4)
    show(-1, 15)
