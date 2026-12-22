def f(a: Float64, b: Float64):
    print(a % b, a // b, a - b * (a // b))


def main():
    f(1.0, 0.1)
    f(0.3, 0.1)
    f(-1.0, 0.1)
    f(1e16, 0.3)
    f(5.3, -0.7)
    f(-1e-20, 3.0)
    f(7.0, 1e300)
    f(1e300, 7.0)
