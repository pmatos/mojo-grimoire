struct R0(Copyable):
    var f0: S0
    var f1: U
    def __init__(out self):
        pass

struct U(Movable):
    var f0: Int

struct S3(ImplicitlyCopyable):
    var f0: Array[S0, 2]

struct S0(ImplicitlyCopyable):
    var f0: Array[S3, 2]
def main():
    print(1)
