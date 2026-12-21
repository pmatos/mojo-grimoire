def show(a: BFloat16, b: BFloat16):
    print(a // b, a % b)


def main():
    show(7.5, 2.0)
    show(-7.5, 2.0)
    show(7.5, -2.0)
    show(-7.5, -2.0)
    show(6.0, 3.0)
    show(-6.0, 3.0)
    show(0.5, 4.0)
    show(-0.5, 4.0)
    show(1.0, 0.0)
    show(-1.0, 0.0)
    show(0.0, 0.0)
    show(0.0, -3.0)
