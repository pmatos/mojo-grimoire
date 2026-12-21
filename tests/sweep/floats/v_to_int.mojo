def show(x: Float64):
    print(Int(x), Int8(x), Int64(x))


def show_u(x: Float64):
    print(UInt8(x), UInt64(x))


def main():
    show(2.9)
    show(-2.9)
    show(0.0)
    show(-0.0)
    show(127.99)
    show(-128.99)
    show_u(2.9)
    show_u(-0.99)
    show_u(255.5)
    show_u(200.75)
