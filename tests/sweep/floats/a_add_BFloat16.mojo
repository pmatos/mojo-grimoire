def show(a: BFloat16, b: BFloat16):
    print(a + b, a - b, a * b, a / b, -a)


def main():
    show(1.5, 2.25)
    show(0.1, 0.2)
    show(1.0, 3.0)
    show(-0.0, 0.0)
    show(-0.0, -0.0)
    show(1.0, -1.0)
    show(1e30, 1e10)
    show(3.0, 1e-3)
    show(2.0, 7.0)
