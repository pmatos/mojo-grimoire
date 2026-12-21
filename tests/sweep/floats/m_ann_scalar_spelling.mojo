def main():
    var a: Scalar[DType.float64] = 0.5
    var b: Float64 = a
    var c: SIMD[DType.float32, 1] = 0.25
    var d: Float32 = c
    print(a + b, c * d)
