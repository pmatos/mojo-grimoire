@fieldwise_init
struct A(Movable):
    var b: Array[B, 2]
    var d: Array[D, 2]

struct B(Movable):
    var c: Array[C, 2]
    def __init__(out self, var c: Array[C, 2]):
        self.c = c^

@fieldwise_init
struct D(Movable):
    var c: List[C]

@fieldwise_init
struct C(Movable):
    var d: Array[D, 2]

def main():
    print(1)
