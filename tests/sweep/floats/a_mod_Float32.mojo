def f(a: Float32, b: Float32):
    print(a % b, a // b, a - b * (a // b))


def main():
    f(1.0, 0.1)
    f(0.3, 0.1)
    f(-1.0, 0.1)
    f(1e8, 0.3)
    f(5.3, -0.7)
    f(-2.25, 0.2777777777777778)
