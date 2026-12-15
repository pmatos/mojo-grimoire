struct A(ImplicitlyCopyable):
    var f0: B
    var f1: U
    def __init__(out self):
        pass

struct B(ImplicitlyCopyable):
    var f0: M
    var f1: D

struct M(Movable):
    var f0: Array[M, 2]

struct D(ImplicitlyCopyable):
    var f0: Array[D, 2]

struct U(Movable):
    var f0: Int
def main():
    print(1)
