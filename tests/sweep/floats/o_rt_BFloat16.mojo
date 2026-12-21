def show(x: Float64):
    print(BFloat16(x), BFloat16(-x))


def main():
    show(3.3895313892515355e38)
    show(3.39e38)
    show(3.40e38)
    show(4.5e38)
    show(6.7e38)
    show(7e38)
    var z = 0.0
    show(1.0 / z)
