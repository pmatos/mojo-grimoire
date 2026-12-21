def main():
    var a = Scalar[DType.bool](True)
    var b: Bool = Bool(a)
    var c: Scalar[DType.bool] = False
    print(a, b, c, a == c, Bool(c))
    if a:
        print("a")
