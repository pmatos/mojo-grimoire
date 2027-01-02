def main() raises:
    comptime u = Float64(0.28417967319651427)
    comptime b = BFloat16(u)
    print(Float64(b))
    print(Float64(BFloat16(0.28417967319651427)))
