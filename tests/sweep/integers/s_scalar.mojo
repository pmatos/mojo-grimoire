def main():
    var a: Scalar[DType.int8] = 5
    var b: Int8 = a
    var c: SIMD[DType.int8, 1] = b
    print(a + b + c)
    var d: Scalar[DType.uint16] = 65535
    var e: UInt16 = d + 1
    print(d, e)
