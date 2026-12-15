struct A(Movable):
    var i: Int
    def __init__(out self, p0: List[B]):
        self.i = 1

def h():
    var b: Bool = 6
    print(b)

@fieldwise_init
struct B(Movable):
    var f0: A
    var t: Array[X, 1]

struct X(Movable):
    var n: NopeX

def main():
    print(1)
