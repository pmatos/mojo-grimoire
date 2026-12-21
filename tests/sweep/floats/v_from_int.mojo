def show(n: Int, m: Int8, u: UInt64):
    print(Float64(n), Float32(n), Float16(n), BFloat16(n))
    print(Float64(m), Float32(m), Float8_e4m3fn(m))
    print(Float64(u), Float32(u))


def main():
    show(9007199254740993, -128, 18446744073709551615)
    show(16777217, 127, 9007199254740993)
    show(-3, 0, 0)
