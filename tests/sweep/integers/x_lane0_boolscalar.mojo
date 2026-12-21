def main():
    var b = Scalar[DType.bool](True)
    print(b[0])
    b[0] = False
    print(b)
