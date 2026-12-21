def main():
    var a = Scalar[DType.int](5)
    var b = Int(a)
    var c = Scalar[DType.int](b)
    print(b, c)
