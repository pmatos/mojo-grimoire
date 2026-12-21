def show(x: Float64):
    print(Float32(x), Float32(-x))


def main():
    show(3.4028234663852886e38)
    show(3.4028235677973366e38)
    show(3.5e38)
    show(6.8e38)
    show(6.9e38)
    show(1e39)
    var z = 0.0
    show(1.0 / z)
