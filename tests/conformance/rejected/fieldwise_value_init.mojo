struct A(Movable):
    var i: Int
    def __init__(out self, p0: List[B]):
        self.i = 1

@fieldwise_init
struct B(Movable):
    var f0: A

def main():
    print(1)
