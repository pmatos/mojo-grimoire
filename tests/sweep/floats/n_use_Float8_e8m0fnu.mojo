def main():
    var x = Float8_e8m0fnu(Float32(1.0))
    var xs: List[Float8_e8m0fnu] = [x, x]
    print(len(xs), Float32(xs[1]))
