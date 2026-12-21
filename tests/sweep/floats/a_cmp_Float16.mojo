def show(a: Float16, b: Float16):
    print(a == b, a != b, a < b, a <= b, a > b, a >= b)


def main():
    show(1.0, 2.0)
    show(2.0, 1.0)
    show(1.5, 1.5)
    show(-0.0, 0.0)
    var z: Float16 = 0.0
    var n = z / z
    show(n, n)
    show(n, 1.0)
    show(1.0 / z, 1.0 / z)
