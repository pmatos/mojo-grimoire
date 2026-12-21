def show(x: Float32, h: Float16, b: BFloat16):
    print(Float64(x), Float64(h), Float32(h), Float64(b), Float32(b))


def main():
    show(0.1, 0.1, 0.1)
    show(3.4028234663852886e38, 65504.0, 3.3895313892515355e38)
