struct S0(ImplicitlyCopyable):
    var f0: S0
    var f1: Array[S1, 2]
    def __del__(deinit self):
        pass

struct S1(ImplicitlyCopyable):
    var f0: Int
    var f1: Array[Array[S3, 2], 2]
    def __init__(out self):
        pass

struct S2(Movable):
    def __init__(out self):
        pass

struct S3(ImplicitlyCopyable):
    var f0: List[S3]
    def __init__(out self):
        pass
    def m0(self):
        var b: Bool = 6
        print(b)

struct S4(ImplicitlyCopyable):
    var f0: Array[Array[S3, 2], 2]
    var f1: Array[S0, 2]
    def m0(self):
        var b: Bool = 6
        print(b)
    def __init__(out self):
        pass
def main():
    print(1)
