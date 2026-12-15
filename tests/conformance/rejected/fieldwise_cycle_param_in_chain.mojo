@fieldwise_init
struct A(Movable):
    var s: Array[S, 2]
struct S(Movable):
    var v: Int
    def __init__(out self, x: List[B]):
        self.v = 1
def h():
    var b: Bool = 6
    print(b)
@fieldwise_init
struct B(Movable):
    var a: Array[A, 2]
def main():
    print(1)
