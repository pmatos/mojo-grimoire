@fieldwise_init
struct A(Movable):
    var b: Array[B, 2]

struct B(Movable):
    var c: Array[C, 2]
    def __init__(out self, x: Int):
        pass

@fieldwise_init
struct C(Movable):
    var a: Array[A, 2]

def h():
    var b: Bool = 6
    print(b)

def main():
    print(1)
