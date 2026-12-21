def main():
    var x = Float4_e2m1fn(1.5)
    var y = Float4_e2m1fn(2.0)
    print(x < y, Float32(x), Float64(y))
