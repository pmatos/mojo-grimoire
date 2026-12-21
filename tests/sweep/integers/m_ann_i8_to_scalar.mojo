def main():
    var n = Int8(3)
    var x: Scalar[DType.int8] = n
    var y: SIMD[DType.int8, 1] = x
    print(x, y)
