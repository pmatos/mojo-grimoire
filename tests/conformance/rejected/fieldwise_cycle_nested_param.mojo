struct A(Movable):
    var b: Array[Array[B, 2], 2]
    def __init__(out self, var b: Array[Array[B, 2], 2]):
        self.b = b^

@fieldwise_init
struct B(Movable):
    var a: Array[A, 2]


def h():
    var b: Bool = 6
    print(b)

def main():
    print(1)
