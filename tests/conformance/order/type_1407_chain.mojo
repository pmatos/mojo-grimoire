struct A(Movable):
    var i: Int
    def __init__(out self, p0: List[C]):
        self.i = 1

def h():
    var b: Bool = 6
    print(b)

@fieldwise_init
struct B(Movable):
    var f0: A

@fieldwise_init
struct C(Movable):
    var mid: B

def main():
    print(1)
