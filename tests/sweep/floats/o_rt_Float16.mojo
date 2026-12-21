def show(x: Float64):
    print(Float16(x), Float16(-x))


def main():
    show(65504.0)
    show(65519.0)
    show(65520.0)
    show(70000.0)
    show(98304.0)
    show(131071.0)
    show(131072.0)
    show(1e6)
    var z = 0.0
    show(1.0 / z)
