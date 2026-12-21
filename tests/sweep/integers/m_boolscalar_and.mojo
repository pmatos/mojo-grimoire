def main():
    var a = Scalar[DType.bool](True)
    var b = Scalar[DType.bool](False)
    print(a & b, a | b, a ^ b, ~a, a == b)
