struct S(Movable):
    var n: Int
    def __init__(out self, x: List[X]):
        self.n = 1

struct X(Movable):
    var y: Array[Y, 2]

@fieldwise_init
struct Y(Movable):
    var s: Array[S, 2]

def h():
    var b: Bool = 6
    print(b)

def main():
    print(1)
