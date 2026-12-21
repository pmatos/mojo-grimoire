def show(x: Float64):
    print(Float8_e5m2fnuz(x), Float8_e5m2fnuz(-x))


def main():
    show(57344.0)
    show(61439.0)
    show(61440.0)
    show(65536.0)
    show(100000.0)
    show(131072.0)
    show(1e9)
    var z = 0.0
    show(1.0 / z)
