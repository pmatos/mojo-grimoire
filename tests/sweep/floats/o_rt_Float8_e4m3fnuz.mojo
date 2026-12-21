def show(x: Float64):
    print(Float8_e4m3fnuz(x), Float8_e4m3fnuz(-x))


def main():
    show(240.0)
    show(247.0)
    show(248.0)
    show(256.0)
    show(300.0)
    show(511.0)
    show(512.0)
    show(1e9)
    var z = 0.0
    show(1.0 / z)
