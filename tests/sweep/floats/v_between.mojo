def show(x: Float64):
    print(Float32(x), Float16(x), Float8_e4m3fn(x), Float8_e5m2(x))


def main():
    show(0.1)
    show(1.0000001)
    show(70000.0)
    show(-1e-8)
    show(1e39)
