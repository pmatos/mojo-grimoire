def show(x: Float64):
    print(Float8_e4m3fn(x), Float8_e4m3fn(-x))


def main():
    show(448.0)
    show(463.0)
    show(464.0)
    show(480.0)
    show(500.0)
    show(511.0)
    show(512.0)
    show(1000.0)
    var z = 0.0
    show(1.0 / z)
