def show(a: Float8_e4m3fnuz, b: Float8_e4m3fnuz):
    print(a + b, a - b, a * b, a / b, -a)


def main():
    show(1.5, 2.25)
    show(0.125, 3.0)
    show(-0.0, 0.0)
    show(-0.0, -0.0)
    show(1.0, -1.0)
    show(10.0, 0.5)
    show(0.75, 0.875)
